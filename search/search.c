// BFS-canonical exhaustive search (written by Fermat for the h_3(3) search-size estimate).
// Enumerates subcubic graphs in which every two edges have endpoints at distance <= 2,
// rooted at an edge (0,1), in BFS order; vertices at level 3 only attach to level 2.
// Counts search nodes and reports how many leaves have >= TARGET edges.
// Build: gcc -O2 -DREG=0 -DGIRTH=0 -o search search.c ; run: ./search 23
//   REG=1     : assume every vertex at level <= 2 has degree 3 (paper's Claim 16)
//   GIRTH=4/5/6 : forbid triangles / also C4 / also C5 (paper's Claims 15, 17, 18)
// NOT a proof artefact: unverified C, used only to size a future kernel-checked search.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXV 32
typedef unsigned int u32;
int TARGET; long long nodes=0, found=0; int maxE=0;
int nv; u32 nb[MAXV]; int deg[MAXV]; int lev[MAXV];
int eu[64], ev[64], ne;
static int gfac[4]={7,3,1,0};
static inline int nearv(int a,int c){ return a==c || (nb[a]>>c&1) || (nb[a]&nb[c]); }
static inline int edgenear(int i,int j){
  return nearv(eu[i],eu[j])||nearv(eu[i],ev[j])||nearv(ev[i],eu[j])||nearv(ev[i],ev[j]); }
// "ball fixed": a closed and all its neighbours closed (closed: index<=lastproc or level3 handled separately)
int lastproc; // vertices with index <= lastproc are processed (closed)
static inline int closed(int a){ return a<=lastproc; }
static inline int fixedball(int a){ if(!closed(a)) return 0; u32 m=nb[a]; while(m){int y=__builtin_ctz(m); m&=m-1; if(!closed(y)) return 0;} return 1; }
static inline int doomedpair(int a,int c){
  if(nearv(a,c)) return 0;
  // a and c at distance >2 now; doomed if ball of a fixed (then c not in B2(a)) or ball of c fixed
  return fixedball(a)||fixedball(c);
}
static int doomed(int i,int j){
  return doomedpair(eu[i],eu[j])&&doomedpair(eu[i],ev[j])&&doomedpair(ev[i],eu[j])&&doomedpair(ev[i],ev[j]);
}
void search(int proc){
  nodes++;
  if(proc==nv || lev[proc]==3){
    for(int i=0;i<ne;i++)for(int j=i+1;j<ne;j++) if(!edgenear(i,j)) return;
    if(ne>maxE) maxE=ne;
    if(ne>=TARGET){ found++; }
    return;
  }
  int fut=0; for(int x=proc;x<nv;x++) if(lev[x]<=2) fut+=(3-deg[x])*gfac[lev[x]];
  if(ne+fut<TARGET) return;
  int x=proc; int fr=3-deg[x];
  int cand[MAXV], nc=0;
  for(int y=proc+1;y<nv;y++) if(deg[y]<3 && !(nb[x]>>y&1) && lev[y]<=lev[x]+1) cand[nc++]=y;
  // enumerate subsets of cand of size<=fr
  for(u32 S=0; S<(1u<<nc); S++){
    int k=__builtin_popcount(S); if(k>fr) continue;
    for(int nw=(REG?fr-k:0); nw<=fr-k; nw++){
      if(nw>0 && lev[x]+1>3) continue;
      if(nv+nw>MAXV) continue;
      // apply
      int sne=ne, snv=nv;
      for(int i=0;i<nc;i++) if(S>>i&1){int y=cand[i]; nb[x]|=1u<<y; nb[y]|=1u<<x; deg[x]++;deg[y]++; eu[ne]=x;ev[ne]=y;ne++;}
      for(int i=0;i<nw;i++){int y=nv++; nb[y]=1u<<x; deg[y]=1; lev[y]=lev[x]+1; nb[x]|=1u<<y; deg[x]++; eu[ne]=x;ev[ne]=y;ne++;}
      int slp=lastproc; lastproc=x;
      int bad=0;
      if(GIRTH){ for(int i=sne;i<ne&&!bad;i++){int a=eu[i],b=ev[i];
          if(nb[a]&nb[b]) bad=1;
          if(GIRTH>=5){ u32 ma=nb[a]&~(1u<<b); while(ma&&!bad){int c=__builtin_ctz(ma); ma&=ma-1; if(nb[c]&nb[b]&~(1u<<a)) bad=1;} }
          if(GIRTH>=6){ /* C5: a-b-c-d-e-a */ u32 ma=nb[a]&~(1u<<b); while(ma&&!bad){int c=__builtin_ctz(ma); ma&=ma-1; u32 mb=nb[b]&~(1u<<a); while(mb&&!bad){int d=__builtin_ctz(mb); mb&=mb-1; if(c!=d && (nb[c]&nb[d])) bad=1;}} }
      }}
      for(int i=0;i<ne&&!bad;i++)for(int j=i+1;j<ne;j++) if(doomed(i,j)){bad=1;break;}
      if(!bad) search(proc+1);
      lastproc=slp;
      // undo
      for(int i=ne-1;i>=sne;i--){int a=eu[i],b=ev[i]; nb[a]&=~(1u<<b); nb[b]&=~(1u<<a); deg[a]--;deg[b]--;}
      ne=sne; nv=snv;
    }
  }
}
int main(int argc,char**argv){
  TARGET=atoi(argv[1]);
  nv=2; nb[0]=2; nb[1]=1; deg[0]=deg[1]=1; lev[0]=lev[1]=0; eu[0]=0;ev[0]=1;ne=1; lastproc=-1;
  search(0);
  printf("target %d nodes %lld found %lld maxE(over explored leaves) %d\n",TARGET,nodes,found,maxE);
}
