\\ Run in this directory: gp -fq verify.gp
\\ All divisions with a backslash are integer divisions.
default(parisizemax, 512000000);
require(ok, msg) = if(!ok, error(msg));
first(qn,sn) = qn*lift(-1/Mod(qn,sn));

verifyterm(row, cert) = {
  my(n=row[1], e=row[2], j=row[3], K=row[4], A=2^n, B=3^n);
  my(r=lift(e/Mod(B,A))+j*A, p=(r*B-e)/A);
  my(cp=cert[2], cr=cert[3]);
  require(n==cert[1] && abs(e)==1 && j>=0, "incorrect certificate index or parameters");
  require(cp[1][1]==p && primecertisvalid(cp), "invalid certificate for p");
  require(cr[1][1]==r && primecertisvalid(cr), "invalid certificate for r");
  require(p!=2 && r!=3 && K==min(p*A,r*B) && K+1==max(p*A,r*B), "wrong factorization");
  require(K+1 < 2*7^n, "base bound");
  my(bases=[2,3,5], total=0, sieved=0, modular=0);
  for(i=1,#bases, for(j=1,#bases,
    if(i==j, next);
    my(q=bases[i], s=bases[j], Q=q^n, S=s^n, t=first(Q,S));
    if(t>=K, next);
    my(period=Q*S, size=(K-1-t)\period+1);
    my(u=t/Q, v=(t+1)/S, live=vectorsmall(size,h,1));
    require(u>65521 && v>65521, "sieve could strike a prime itself");
    forprime(l=2,65521,
      if(S%l,
        my(h=lift(-Mod(u,l)/Mod(S,l)));
        forstep(z=h+1,size,l,live[z]=0)));
    forprime(l=2,65521,
      if(Q%l,
        my(h=lift(-Mod(v,l)/Mod(Q,l)));
        forstep(z=h+1,size,l,live[z]=0)));
    total+=size;
    for(h=1,size,
      if(!live[h], sieved++; next);
      my(x=u+(h-1)*S, y=v+(h-1)*Q);
      require(lift(Mod(2,x)^(x-1))!=1 || lift(Mod(2,y)^(y-1))!=1,
              "a smaller pair survived Fermat checks");
      modular++);
  ));
  print("n=",n,": digits=",#digits(K),", smaller CRT candidates=",total,
        ", small-divisor exclusions=",sieved,", Fermat exclusions=",modular);
}

verify_range(lo,hi) = {
  my(bases=[2,3,5,7], tests=0, worst=-1, where=[]);
  for(n=lo,hi,
    my(T=10^n);
    for(i=1,#bases, for(j=i+1,#bases,
      if(i==1 && j==2, next);
      my(Q=bases[i]^n,S=bases[j]^n,t=first(Q,S));
      \\ If t is the first solution for (q,s), Q*S-1-t is first for (s,q).
      my(u=Q*S-1-t, m=min(t,u), ratio=T\m);
      if(ratio>worst,
        worst=ratio;
        where=if(m==t,[n,bases[i],bases[j]],[n,bases[j],bases[i]]));
      tests+=2)));
  print("n=",lo,"..",hi,": oriented classes=",tests,
        ", strict bound 10^n / ",worst+1,", extremal [n,q,s]=",where);
  require(worst==374625 && where==[4984,5,2],"different extremal ratio");
}

main() = {
  my(rows=read("terms.txt"), certs=read("certificates.txt"));
  require(#rows==4 && #certs==4,"missing term");
  for(i=1,4,require(rows[i][1]==1279+i,"missing exponent"); verifyterm(rows[i],certs[i]));
  verify_range(1281,10000);
  print("PASS");
}
iferr(main(), E, print(E); quit(1));
quit;
