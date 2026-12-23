import CodexBProyectar

/- Codex B · Se escoge una copia base con tanta precisión como se pida.
   El árbol admite luego todos los múltiplos positivos del incremento. -/
namespace CodexBBaseLocal
open Filter Salidas Reinicios CodexBEntorno CodexBEntornoZona CodexBFila
open CodexBEntrada CodexBArbolCima CodexBCertificadoLocal CodexBProgresionCopia
open CodexBDespuesCima CodexBProyectar CodexBBajada CodexBPeriodoLocal
variable {x X a b K H i r : ℕ}

theorem elige {P : ℕ → Prop} (m : Suave a) (t : ∀ᶠ d in cerca, P d) :
    ∃ r, Suave r ∧ 6∣r ∧ P (a*r) := by
  obtain ⟨k,w,e⟩ := bases m (((cociente m).eventually
    (show ∀ᶠ d in cerca, 6∣d from precision 1)).and t)
  obtain ⟨u,f⟩ := w
  have v : u∣6^k := by rw [f];exact dvd_mul_left _ _
  refine ⟨u,⟨k,v⟩,?_,by rw [←f];exact e.2⟩
  have j := e.1
  rw [f,Nat.mul_div_cancel_left _ m.pos] at j
  exact j

theorem prepara (p : 0<x) (h : 0<H) (q : Suave r) (v : 6∣r)
    (u : X=x+Modulo K H*r) (l : i≤K) (e : Llega b i X)
    (g : 3^(H+H)<b+1) (c : Corto b H) :
    ∃ s A, Datos b s H A ∧ Punto b s H A X x (Modulo K H*r) ∧ 2^(K-i)∣A := by
  let A := aumento K i x*r
  have t := (menos h c e).le
  have w : CodexBTraslado.paso H i x*A=Modulo K H*r := by
    unfold A
    rw [←mul_assoc,origen l t]
  have j : X=x+CodexBTraslado.paso H i x*A := by rw [w];exact u
  have z : b+1=iterar i x+3^H*A := by rw [←e.1,j,(CodexBTraslado.sube t _ _).1]
  have d : Datos b (iterar i x) H A :=
    ⟨BasesPadres.positivo _ _ p,h,g,c,((dos _).prod (tres _)).prod q,
      dvd_mul_of_dvd_right v _,z⟩
  refine ⟨_,_,d,by rw [←w];exact posicion d e rfl j,?_⟩
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega : K-i≤K-i+1)) _) _

theorem ciclo (p : Admite x) (s : Repite x) :
    ∃ X b H y A a d, Admite X ∧ X≤b ∧ Datos b y H A ∧ Punto b y H A X x a ∧
      Baja b d ∧ 2^d∣A := by
  obtain ⟨K,H,u⟩ := CodexBEntornoCiclo.modelo p s
  obtain ⟨r,q,v,g,h,b,i,l,e,c,w,f⟩ := elige (suave K H) u
  obtain ⟨y,A,t,m,z⟩ := prepara (by have := p.1;omega : 0<x) h q v rfl l w e c
  exact ⟨_,b,H,y,A,_,_,g,interior w g f,t,m,f,z⟩

theorem fuga (p : Admite x) (s : ¬Repite x) (C : ℕ) {P : ℕ → Prop}
    (w : ∀ᶠ d in cerca, P (x+d)) :
    ∃ X b H y A a, Admite X ∧ X≤b ∧ Datos b y H A ∧ Punto b y H A X x a ∧
      C*X≤b ∧ P X := by
  have px : 0<x := by have := p.1;omega
  obtain ⟨j,t⟩ := CodexBPrecioOrbita.sube px (CodexBEntrada.fuga.mp s) C
  let K := j+1
  have f := CodexBPermanentePrecio.superacion (t K (by unfold K;omega))
  obtain ⟨H,u,m⟩ := prefijo px K
  obtain ⟨r,q,v,a,g,e,c,z⟩ := elige (suave K H)
    ((CodexBEntornoZona.adm p).and (w.and (f.and (m.and (alto (3^(H+H)))))))
  let X := x+Modulo K H*r
  obtain ⟨b,i,l,o⟩ := maximo a (by unfold K;omega : 0<K)
  have cap := c i o.1 b o.2.1
  obtain ⟨i',r',d⟩ := CodexBPrimerExceso.hasta (entrada o)
  have k : i' ≤ i := by
    by_contra! t'
    have := d _ t'
    have := o.2.1
    omega
  obtain ⟨y,A,n,h,_⟩ := prepara px u q v rfl (k.trans o.1) ⟨r',d⟩ (by omega) cap
  exact ⟨X,b,H,y,A,_,a,l,n,h,by have := o.2.2 K le_rfl;unfold X;omega,g⟩

end CodexBBaseLocal

#print axioms CodexBBaseLocal.elige
#print axioms CodexBBaseLocal.prepara
#print axioms CodexBBaseLocal.ciclo
#print axioms CodexBBaseLocal.fuga
