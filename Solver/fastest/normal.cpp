#include <cstdint>
#include <cstdlib>
#include "nqueens.h"
namespace {
using M32 = uint32_t; using U64 = uint64_t; using Res = std::vector<std::vector<int>>;
inline M32 revM(M32 m, int n) {
  m = ((m & 0x5555u) << 1) | ((m >> 1) & 0x5555u); m = ((m & 0x3333u) << 2) | ((m >> 2) & 0x3333u);
  m = ((m & 0x0f0fu) << 4) | ((m >> 4) & 0x0f0fu); return (((m & 255u) << 8) | (m >> 8)) >> (16 - n);
}
inline M32 nextSet(M32 s) { M32 b = s & -s, c = s + b; return c | (((c ^ s) >> 2) >> __builtin_ctz(b)); }
template <int N, int R> void smallDfs(M32 fc, M32 d1, M32 d2, U64 p, U64* orb, size_t& cnt, size_t& tot) {
  M32 av = fc & ~(d1 | d2); if constexpr (R == 0) av &= (1u << ((N + 1) / 2)) - 1u;
  if constexpr (R == N - 2) {
    if (fc & (fc >> 1)) return;
    while (av) {
      M32 q = av & -av; av ^= q; M32 last = fc ^ q; if (last & ((d1 << 1) | (d2 >> 1))) continue;
      U64 full = p | (U64(__builtin_ctz(q)) << (4 * R)) | (U64(__builtin_ctz(last)) << (4 * (R + 1)));
      bool mir = (full & 15u) < (N / 2); orb[cnt++] = full | (mir ? (U64{1} << 63) : 0ULL); tot += mir ? 2 : 1;
    }
  } else while (av) { M32 q = av & -av; av ^= q; smallDfs<N, R + 1>(fc ^ q, (d1 | q) << 1, (d2 | q) >> 1, p | (U64(__builtin_ctz(q)) << (4 * R)), orb, cnt, tot); }
}
template <int N> Res runSmall() {
  U64 orb[352]; size_t cnt = 0, tot = 0; smallDfs<N, 0>((1u << N) - 1u, 0, 0, 0, orb, cnt, tot);
  Res res; res.reserve(tot); int a[N], b[N];
  for (size_t i = 0; i < cnt; ++i) {
    U64 p = orb[i]; bool mir = (p >> 63) != 0;
    for (int r = 0; r < N; ++r, p >>= 4) { a[r] = int(p & 15); b[r] = N - 1 - a[r]; }
    res.emplace_back(a, a + N); if (mir) res.emplace_back(b, b + N);
  }
  return res;
}
template <int N> struct StripNormal {
  static constexpr M32 kB = (1u << N) - 1u;
  static constexpr int B0 = N == 12 ? 6 : 5, B1 = B0, B2 = N == 10 ? 4 : 5, B3 = B2, S1 = B0, S2 = B0 + B1, S3 = S2 + B2;
  struct Lay { U64 f, sh[2]; }; struct Grp { Lay it[6]; unsigned sz; }; struct Half { M32 d[720], p[720]; unsigned sz; };
  uint8_t idx[1u << N]; Grp grp[1 + (N == 12 ? 0 : N * (N - 1) / 2) + N * (N - 1) * (N - 2) / 6];
  Half top, bot; U64 pl[32], b0[1u << B0], b1[1u << B1], b2[1u << B2], b3[1u << B3], orb[4096];
  void prep() {
    unsigned gc = 0; U64 ray[N]; for (int c = 0; c < N; ++c) ray[c] = (U64{1} << (2 * c)) | (U64{2} << (2 * (N - 1 - c)));
    auto add = [](Grp& g, U64 a, M32 cs) {
      auto& x = g.it[g.sz++]; U64 p = U64(cs) << 36; x.f = a | p;
      for (int i = 0; i < 2; ++i) { int o = N / 4 + i; x.sh[i] = (a << (2 * o)) | (p << (4 * o)); }
    };
    for (int a = 0; a < N; ++a) for (int b = a + 1; b < N; ++b) {
      M32 pr = (1u << a) | (1u << b);
      if constexpr (N != 12) { idx[pr] = ++gc; grp[gc].sz = 0; if (b - a > 1) { add(grp[gc], ray[a] | (ray[b] << 2), a | (b << 4)); add(grp[gc], ray[b] | (ray[a] << 2), b | (a << 4)); } }
      for (int c = b + 1; c < N; ++c) {
        idx[pr | (1u << c)] = ++gc; auto& g = grp[gc]; g.sz = 0;
        auto mid = [&](int l, int m, int r) {
          if (r - l == 2 || std::abs(l - m) == 1 || std::abs(r - m) == 1) return;
          U64 cm = ray[m] << 2; add(g, ray[l] | cm | (ray[r] << 4), l | (m << 4) | (r << 8)); add(g, ray[r] | cm | (ray[l] << 4), r | (m << 4) | (l << 8));
        };
        mid(a, b, c); mid(b, a, c); mid(a, c, b);
      }
    }
  }
  template <int H> void build(M32 set, Half& out, int sh) {
    out.sz = 0; M32 sub = (H % 2 == 0) ? (set ^ (set & -set)) : set; constexpr M32 cr = (1u << (2 * (N - 1))) - 1u;
    for (M32 f = sub; f; f &= f - 1) for (M32 s = f & (f - 1); s; s &= s - 1) {
      M32 a = (f & -f) | (s & -s); if constexpr (H == 6) a ^= sub;
      const auto &ug = grp[idx[a]], &lg = grp[idx[set ^ a]];
      for (unsigned j = 0; j < lg.sz; j += 2) for (unsigned i = 0; i < ug.sz; i += 2) {
        auto comb = [&](unsigned ui, unsigned li) {
          U64 u = ug.it[ui].f, l = lg.it[li].sh[H / 2 - N / 4], jn = u | l; unsigned k = out.sz; bool ok = (u & l) == 0;
          out.d[k] = M32(jn >> (2 * sh)) & cr; out.p[k] = M32(jn >> 36);
          if constexpr (H % 2 == 0) { U64 rv = lg.it[li ^ 1].f | ug.it[ui ^ 1].sh[H / 2 - N / 4]; out.d[k + 1] = M32(rv >> (2 * sh)) & cr; out.p[k + 1] = M32(rv >> 36); out.sz += 2 * unsigned(ok); }
          else out.sz += unsigned(ok);
        };
        comb(i, j); comb(i + 1, j); comb(i, j + 1); comb(i + 1, j + 1);
      }
    }
  }
  template <int B> static void mkT(U64* t, const U64* s) { t[0] = 0; for (int b = 0; b < B; ++b) for (unsigned m = 0, sp = 1u << b; m < sp; ++m) t[sp + m] = t[m] | s[b]; }
  void idxTop(unsigned st, unsigned len) {
    for (unsigned i = 0; i < 32; ++i) pl[i] = 0;
    for (unsigned i = 0; i < (len < 32 ? len : 32); ++i) pl[i] = top.d[st + i];
    for (unsigned i = 32; i < len; ++i) pl[i - 32] |= U64(top.d[st + i]) << 32;
    auto tr = [&](unsigned w, U64 m) { for (unsigned b = 0; b < 32; b += 2 * w) for (unsigned k = b; k < b + w; ++k) { U64 sw = ((pl[k] >> w) ^ pl[k + w]) & m; pl[k] ^= sw << w; pl[k + w] ^= sw; } };
    tr(1, 0x5555555555555555ULL); tr(2, 0x3333333333333333ULL); tr(4, 0x0f0f0f0f0f0f0f0fULL); tr(8, 0x00ff00ff00ff00ffULL); tr(16, 0x0000ffff0000ffffULL);
    mkT<B0>(b0, pl); mkT<B1>(b1, pl + S1); mkT<B2>(b2, pl + S2); mkT<B3>(b3, pl + S3);
  }
  Res run() {
    prep(); size_t oc = 0, tot = 0;
    for (M32 a = (1u << (N / 2)) - 1u; a < kB; a = nextSet(a)) {
      M32 b = kB ^ a, m = revM(a, N); if (m < a) continue;
      M32 im = a == m ? 1u : 3u, cim[N]{};
      if constexpr (N % 2 == 0) { if (b < a || (kB ^ m) < a) continue; if (b != m) im |= (b == (kB ^ m) ? 4u : 12u); }
      else {
        bool any = false;
        for (M32 cs = b; cs; cs &= cs - 1) {
          M32 q = cs & -cs, lo = b ^ q, rl = revM(lo, N); int c = __builtin_ctz(q), rv = N - 1 - c; M32 key = (a << 4) | c, k = 0;
          if (key <= ((m << 4) | rv) && a < lo && key <= ((rl << 4) | rv)) k = (c == rv) ? ((a == m ? 1u : 3u) | (lo != m ? (lo == rl ? 4u : 12u) : 0u)) : 15u;
          cim[c] = k; any |= (k != 0);
        }
        if (!any) continue;
      }
      build<N / 2>(a, top, N / 2); if (!top.sz) continue; build<N - N / 2>(b, bot, 0); if (!bot.sz) continue;
      for (unsigned st = 0; st < top.sz; st += 64) {
        unsigned len = top.sz - st < 64 ? top.sz - st : 64; U64 valid = ~U64{0} >> (64 - len); idxTop(st, len);
        for (unsigned j = 0; j < bot.sz; ++j) {
          M32 img = (N % 2) ? cim[bot.p[j] & 15u] : im; if (!img) continue;
          M32 d = bot.d[j]; U64 hit = valid & ~(b0[d & ((1u << B0) - 1)] | b1[(d >> S1) & ((1u << B1) - 1)] | b2[(d >> S2) & ((1u << B2) - 1)] | b3[d >> S3]);
          if (!hit) continue;
          unsigned pop = __builtin_popcount(img); U64 pref = (U64(bot.p[j]) << (4 * (N / 2))) | (U64(img) << (4 * N));
          while (hit) { U64 bit = hit & -hit; hit ^= bit; orb[oc++] = pref | top.p[st + __builtin_ctzll(bit)]; tot += pop; }
        }
      }
    }
    Res res; res.reserve(tot); int r0[N], r1[N], r2[N], r3[N];
    for (size_t i = 0; i < oc; ++i) {
      U64 p = orb[i]; unsigned img = unsigned(p >> (4 * N));
      for (int r = 0; r < N; ++r, p >>= 4) { int c = int(p & 15); r0[r] = c; r1[N - 1 - r] = c; r2[r] = N - 1 - c; r3[N - 1 - r] = N - 1 - c; }
      res.emplace_back(r0, r0 + N); if (img & 4) res.emplace_back(r1, r1 + N);
      if (img & 2) { res.emplace_back(r2, r2 + N); if (img & 8) res.emplace_back(r3, r3 + N); }
    }
    return res;
  }
};
template <int N> __attribute__((noinline)) Res runStrip() { StripNormal<N> s; return s.run(); }
}  
std::vector<std::vector<int>> solveNQueens(int n) {
  switch (n) {
    case 1: return {{0}}; case 4: return runSmall<4>(); case 5: return runSmall<5>(); case 6: return runSmall<6>();
    case 7: return runSmall<7>(); case 8: return runSmall<8>(); case 9: return runSmall<9>();
    case 10: return runStrip<10>(); case 11: return runStrip<11>(); case 12: return runStrip<12>(); default: return {};
  }
}
