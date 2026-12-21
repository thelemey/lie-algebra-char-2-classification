// Независимый расчёт H2 над F4. Порядок V0,V1,E0,E1,F0,F1,G.
// g++ -O3 -std=c++17 h2_f4.cpp -o h2_f4 && ./h2_f4
#include <bits/stdc++.h>
using namespace std;
using Mat=array<int,7>;
using Sub=array<int,3>;
constexpr int n=1<<14;
Mat ad[n];
int m[4][n], P[4][4]={{0,0,0,0},{0,1,2,3},{0,2,3,1},{0,3,1,2}};
int at(int x,int i){return (x>>(2*i))&3;}
int e(int i){return 1<<(2*i);}
int act(const Mat& A,int x){
 int y=0;
 while(x){int i=__builtin_ctz(x)/2;y^=m[at(x,i)][A[i]];x^=at(x,i)<<(2*i);}
 return y;
}
int br(int x,int y){return act(ad[x],y);}
int reduce(int x,const Sub& B){
 for(int y:B)if(y)x^=m[at(x,__builtin_ctz(y)/2)][y];
 return x;
}
int norm(int x){return x?m[P[at(x,__builtin_ctz(x)/2)][at(x,__builtin_ctz(x)/2)]][x]:0;}
void add(Sub& B,int x){
 x=norm(reduce(x,B));
 if(!x)return;
 for(int& y:B)if(y)y^=m[at(y,__builtin_ctz(x)/2)][x];
 for(int& y:B)if(!y||__builtin_ctz(y)>__builtin_ctz(x)){swap(y,x);if(!x)return;}
 assert(false);
}
set<Sub> one,three;
long long visits=0;
bool selfnorm(const Sub& B){
 Mat D={};
 for(int h:B)if(h)for(int j=0;j<7;j++){
   int u=0;
   for(int i=0;i<7;i++)u^=at(reduce(ad[h][i],B),j)<<(2*i);
   for(int i=0;u&&i<7;i++)if(at(u,i)){
     if(D[i])u^=m[at(u,i)][D[i]];
     else{D[i]=norm(u);break;}
   }
 }
 return count(D.begin(),D.end(),0)==count_if(B.begin(),B.end(),[](int x){return x!=0;});
}
void inspect(const Sub& B){
 visits++;
 // Трёхмерная нильпотентная алгебра имеет центральный коммутант.
 for(int i=0;i<3;i++)for(int j=0;j<i;j++){
   int z=br(B[i],B[j]);
   if(reduce(z,B))return;
   if(z)for(int h:B)if(br(h,z))return;
 }
 if(selfnorm(B))three.insert(B);
}
void rref(Sub B,int j){
 if(j==3){inspect(B);return;}
 int start=__builtin_ctz(B[j])/2;
 for(int u=0;u<(n>>(2*(start+1)));u++){
   int v=u<<(2*(start+1));
   bool ok=true;
   for(int k=j+1;k<3;k++)if(at(v,__builtin_ctz(B[k])/2))ok=false;
   if(ok){B[j]^=v;rref(B,j+1);B[j]^=v;}
 }
}
vector<Mat> group;
int orbits(const set<Sub>& subs){
 set<Sub> seen;
 int k=0;
 for(auto B:subs)if(!seen.count(B)){
   k++;
   for(auto& phi:group){
     Sub C={};for(int h:B)add(C,act(phi,h));
     assert(subs.count(C));seen.insert(C);
   }
 }
 return k;
}
Mat sq(Mat A){Mat B;for(int j=0;j<7;j++)B[j]=act(A,A[j]);return B;}
int main(){
 int K[7][7]={{0,0,0,2,4,0,32},{0,0,2,1,8,4,16},{0,2,0,8,0,32,64},
 {2,1,8,0,32,16,0},{4,8,0,32,0,64,0},{0,4,32,16,64,0,0},{32,16,64,0,0,0,0}};
 for(int a=0;a<4;a++)for(int x=0;x<n;x++)for(int j=0;j<7;j++)m[a][x]^=P[a][at(x,j)]<<(2*j);
 for(int x=1;x<n;x++)for(int i=0;i<7;i++)for(int j=0;j<7;j++)
    if(K[i][j])ad[x][j]^=m[at(x,i)][e(__builtin_ctz(K[i][j]))];
 for(int a=1;a<4;a++)for(int b=0;b<4;b++)for(int c=0;c<4;c++){
   int v=P[b][b],w=P[v][b];
   Mat U={1^(b<<4)^(v<<8)^(v<<10)^(w<<12),4^(b<<6)^(v<<8)^(c<<10)^((P[b][c]^w)<<12),
      16^(v<<12),64^(b<<10)^(c<<12),256,1024^(b<<12),4096};
   int diag[]={P[a][a],P[a][a],1,1,a,a,P[a][a]};
   for(int j=0;j<7;j++)U[j]=m[diag[j]][U[j]];
   for(int i=0;i<7;i++)for(int j=0;j<i;j++)assert(br(U[i],U[j])==act(U,br(e(i),e(j))));
   group.push_back(U);
 }
 for(int x=1;x<n;x++)if(x==norm(x)&&selfnorm({x,0,0}))one.insert({x,0,0});
 for(int i=0;i<7;i++)for(int j=i+1;j<7;j++)for(int k=j+1;k<7;k++)rref({e(i),e(j),e(k)},0);
 cout<<"3-spaces "<<visits<<", H1 "<<one.size()<<"/"<<orbits(one)<<", H3 "<<three.size()<<"/"<<orbits(three)<<endl;
 int total=0;
 set<Mat> ids,seen;
 Mat T=sq(ad[e(3)]),M=sq(ad[e(1)]),N=sq(ad[e(4)]);
 for(int y=1;y<64*n;y++){
   Mat X=ad[y%n];
   for(int i=0;i<7;i++)X[i]^=m[at(y,7)][T[i]]^m[at(y,8)][M[i]]^m[at(y,9)][N[i]];
   if(sq(X)==X)ids.insert(X);
 }
 for(auto X:ids)if(!seen.count(X)){
    total++;
    for(auto U:group){
      Mat Y;for(int j=0;j<7;j++)Y[j]=act(U,X[j]);
      for(int i=0;i<7;i++){
        int k=i;while(!at(U[k],i))k++;
        swap(U[k],U[i]);swap(Y[k],Y[i]);
        int s=at(U[i],i);U[i]=m[P[s][s]][U[i]];Y[i]=m[P[s][s]][Y[i]];
        for(int j=0;j<7;j++)if(j!=i){
           int t=at(U[j],i);U[j]^=m[t][U[i]];Y[j]^=m[t][Y[i]];
        }
      }
      assert(ids.count(Y));seen.insert(Y);
    }
 }
 cout<<"E nonzero idempotents "<<ids.size()<<"/"<<total<<endl;
}
