import CodexBPuenteAlto

/- Codex B · Se puede cerrar la lista en la V de cualquier padre.
   La nueva V se visita por primera vez desde el lado par y su
   otro brazo tiene un único paso. -/
namespace CodexBUltimoBrazo
open Salidas Reinicios IgualdadIdentitaria CodexBTramosAltos CodexBRachaDeEnlace
open CodexBArranque CodexBPadresAltos CodexBPuenteAlto CodexBVertice CodexBPrimeraV
open CodexBCincoDescartes (Descarta descarta)
attribute [local irreducible] T iterar peso camino QuinceMenos.pendientes
variable {x y z v m n i l r : ℕ}

def V (y : ℕ) := 3*y+1
def Cierre (d x y : ℕ) :=
  0<x ∧ 131072*x<V y ∧ y%2=1 ∧ Alto x (V y) (d+1) ∧ Brazo (V y) (2*V y) x d

theorem da (p : Cierre m x y) :
    Par (V y) x y m 0 ∧ Descarta y x ∧ Alto y (V y) 1 := by
  obtain ⟨a,b,c,t,d⟩ := p
  have l : x<y := by rw [V] at b;omega
  have v : EsV (V y) := by rw [EsV,V];omega
  have q : Brazo (V y) (impar (V y)) y 0 := by
    refine ⟨by rw [camino,impar,V];omega,?_,?_⟩
    · rw [paso_impar (brazos v).1,←(brazos v).2.1]
    intro i hi
    rw [show i=0 by omega,camino,V];omega
  refine ⟨par v d q,descarta a l ⟨1,m+1,(extremo q).trans t.1.symm⟩,extremo q,?_⟩
  intro i u h
  rw [show i=1 by omega,extremo q,V];omega

theorem alarga (p : Paso m x y) (q : Cierre n y z) (h : 0<x) :
    Cierre (m+n) x z := by
  obtain ⟨_,b,c,u,f⟩ := q
  have s : 131072*x<V z := (Nat.mul_le_mul_left 131072 p.1.le).trans_lt b
  refine ⟨h,s,c,by rw [add_assoc];exact une p.2.1 u,
    by rw [camino_suma,p.2.1.1,f.1],f.2.1,?_⟩
  intro i l
  by_cases e : i≤m
  · exact ((p.2.2 i e).trans_lt b).ne
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ i by omega)
  rw [camino_suma,p.2.1.1]
  exact f.2.2 j (by omega)

theorem ultimo (p : Alto x (2^(l+1)*v) m) (a : x<v) (q : ∀ i≤m, camino i x≠v) :
    Alto x v (m+l+1) ∧ Brazo v (2*v) x (m+l) := by
  refine ⟨by rw [add_assoc];exact cola p a,?_,by rw [paso_par (by omega)];omega,?_⟩
  · rw [camino_suma,p.1,pow_succ,mul_assoc,(divisiones _ _).1]
  intro i h
  by_cases l0 : i≤m
  · exact q i l0
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ i by omega)
  rw [camino_suma,p.1,pow_succ,mul_assoc]
  have := (divisiones (2*v) l).2.2 j (by omega)
  omega

theorem escala {A B w : ℕ} (f : B*(32768*131072+1)<A) (t : w≤32768*v)
    (e : A*(z+1)=B*(w+1)) : 131072*(z+1)<v := by
  by_contra! l
  have g : w+1≤(32768*131072+1)*(z+1) := by omega
  have h := Nat.mul_lt_mul_of_pos_right f (Nat.succ_pos z)
  rw [e,mul_assoc] at h
  exact (Nat.mul_le_mul_left B g).not_gt h

theorem arma (p : Alto x z m) (q : Tope x m (131072*x)) (c : 2*x<z)
    (a : 0<x) (b : y%2=1) (u : V y%9≠7) (h : 0<l) (g : l≤15)
    (e : Racha 64 z (2^l*V y)) : Cierre (m+128+l-1) x y := by
  have t : 2^l*V y≤32768*V y :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) g)
  have w : 131072*x<V y ∧ 3*z+1<V y := by
    have a1 := escala (A:=3^64) (B:=2^64) (z:=z) (by decide +kernel) t e
    omega
  obtain ⟨f,_,_⟩ := CodexBRachaDeEnlace.avanza e
  have z1 : ∀ i≤m+128, camino i x≠V y := by
    intro i hi
    by_cases j : i≤m
    · exact ((q i j).trans_lt w.1).ne
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ i by omega)
    rw [camino_suma,p.1]
    exact evita e w.2 (by rw [V];omega) u k (by omega)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [show m+128+(l+1)-1=m+128+l by omega]
  exact ⟨a,w.1,b,ultimo (une p f) (by omega) z1⟩

end CodexBUltimoBrazo
#print axioms CodexBUltimoBrazo.da
#print axioms CodexBUltimoBrazo.alarga
#print axioms CodexBUltimoBrazo.arma
