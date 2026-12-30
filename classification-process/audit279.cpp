// Exact checks for Note 279. C++17, with assertions enabled.
#ifdef NDEBUG
#error Run with assertions
#endif
#include <bits/stdc++.h>
using namespace std;
using Row=vector<pair<int,int>>;
int M[8][8],I[8];
void field(){
 for(int a=1;a<8;++a)for(int b=1;b<8;++b){
   int v=0;
   for(int x=a,y=b;y;y>>=1){
     if(y&1)v^=x;
     x<<=1;
     if(x&8)x^=11;
   }
   M[a][b]=v;
   if(v==1)I[a]=b;
 }
}
struct Elim{
 vector<Row> p;
 vector<int> v;
 vector<unsigned long long> bits;
 int r=0,top=-1;
 Elim(int n):p(n),v(n),bits((n+63)/64){}
 void add(int k,int a){
   if(!a)return;
   if(!v[k] || v[k]==a)bits[k>>6]^=1ULL<<(k&63);
   v[k]^=a;
   top=max(top,k>>6);
 }
 void put(){
   while(top>=0){
     if(!bits[top]){--top;continue;}
     int k=64*top+63-__builtin_clzll(bits[top]);
     int a=v[k];
     assert(a);
     if(!p[k].empty()){
       for(auto [j,c]:p[k])add(j,M[a][c]);
     }else{
       ++r;
       for(;top>=0;--top){
         while(bits[top]){
            int l=64*top+__builtin_ctzll(bits[top]);
            p[k].emplace_back(l,M[I[a]][v[l]]);
            v[l]=0;
            bits[top]&=bits[top]-1;
         }
       }
     }
   }
 }
};
#ifndef DIM
#define DIM 508
#endif
const int N=DIM;
vector<vector<Row>> T(N,vector<Row>(N));
int w[N];
vector<int> V[64];
void load(bool diag){
 if(diag)for(int i=0;i<N;i++){cin>>w[i];assert(cin && w[i]>=0 && w[i]<64); V[w[i]].push_back(i);}
 string s;
 while(getline(cin,s)){
   if(s.empty())continue;
   istringstream f(s);int i,j,k,c;
   f>>i>>j;
   assert(f && i>=0 && i<j && j<N && T[i][j].empty());
   while(f>>k){
      f>>c;
      assert(f && k>=0 && k<N && c>0 && c<8);
      if(diag)assert((w[i]^w[j])==w[k]);
      T[i][j].emplace_back(k,c);
   }
   assert(!T[i][j].empty());T[j][i]=T[i][j];
 }
}
void jacobi(){
 int n=0,v[N]={},touched[N],mark[N]={};
 for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)for(int k=j+1;k<N;k++){
    ++n;
    int m=0;
    auto term=[&](int a,int b,int c){
       for(auto [h,u]:T[a][b])for(auto [l,d]:T[h][c]){
          v[l]^=M[u][d];
          if(mark[l]!=n){mark[l]=n;touched[m++]=l;}
       }
    };
    term(i,j,k);term(j,k,i);term(k,i,j);
    for(int h=0;h<m;h++)if(v[touched[h]]){
        cerr<<"Jacobi fails "<<i<<" "<<j<<" "<<k<<" "<<touched[h]<<endl;
        exit(1);
    }
 }
 cout<<"Jacobi "<<n<<endl;
}
void obstruction(){
 int idx[N][N]={},d=N;
 for(int i=0;i<N;i++)for(int j:V[w[i]])idx[i][j]=d++;
 assert(d==N+(N==508?4048:2000));
 Elim e(d);
 vector<Row> q(N);
 for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){
    for(int l=0;l<N;l++){
       if(T[i][l].empty()||T[j][l].empty())continue;
       for(auto [a,f]:T[i][l])for(auto [b,g]:T[j][l])for(auto [k,t]:T[a][b])
           q[k].emplace_back(l,M[M[f][g]][t]);
    }
    for(int k:V[w[i]^w[j]]){
       for(auto [l,t]:T[i][j])e.add(idx[l][k],t);
       for(int h:V[w[i]])for(auto [x,t]:T[h][j])if(x==k)e.add(idx[i][h],t);
       for(int h:V[w[j]])for(auto [x,t]:T[i][h])if(x==k)e.add(idx[j][h],t);
       for(auto [l,t]:q[k])e.add(l,t);
       q[k].clear();e.put();
    }
 }
 int r=0;
 for(int i=0;i<N;i++)if(!e.p[i].empty())r++;
 cout<<"delta "<<e.r-r<<" augmented "<<e.r<<" j "<<r<<endl;
}
void cohomology(){
 // Trivial coefficients, degree zero. All nonzero degrees are detected by inner derivations.
 int id[N][N]={},d=0;
 Elim cob(N);
 for(int i=0;i<N;++i)for(int j=i+1;j<N;++j)if(w[i]==w[j]){
    id[i][j]=id[j][i]=d++;
    for(auto [h,c]:T[i][j])cob.add(h,c);
    cob.put();
 }
 assert(cob.r==4 && d==(N==508?1770:874));
 Elim e(d);
 for(int i=0;i<N;++i)for(int j=i+1;j<N;++j)
   for(int k:V[w[i]^w[j]])if(k>j){
     auto term=[&](int a,int b,int c){
       for(auto [l,u]:T[a][b])if(l!=c)e.add(id[l][c],u);
     };
     term(i,j,k);term(j,k,i);term(k,i,j);
     e.put();
   }
 cout<<"C2 "<<d<<" rank d2 "<<e.r<<" B2 "<<cob.r<<" H2 "<<d-e.r-cob.r<<endl;
}
int main(int argc,char**argv){
 field();assert(argc==2);
 string op=argv[1];
 assert(op=="jacobi"||op=="rank");
 load(op=="rank");
 if(op=="jacobi")jacobi();else {cohomology();obstruction();}
}
