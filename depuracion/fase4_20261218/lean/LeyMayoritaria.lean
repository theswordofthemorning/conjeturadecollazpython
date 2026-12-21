import Mayoria
import ColaCeros

/- El precio admisible aumenta con m. Superar la mitad entre las
   prolongaciones garantiza un menor en el origen con los mismos topes.
   Se separan esa implicación local y la equivalencia global. -/
namespace LeyMayoritaria
open Salidas Reinicios CuentaRamas Mayoria IgualdadIdentitaria
variable {m h H J B A N : ℕ}

def radio (m : ℕ) := (m-1)/2
def cuota (m : ℕ) := Nat.sqrt (18*radio m)

def Mayor (m B H J A N : ℕ) : Prop :=
  N < 2*casos N (fun t => Visita 3 (cuota m) m B H J (A+t))

def Prueba (m B : ℕ) : Prop :=
  ∃ H J, 0<J ∧ Mayor m B H J (inicio m H J) (3^J)

theorem limites (hm : 3≤m) :
    4≤cuota m ∧ cuota m < 3*(2*radio m+1) ∧ cuota m ^2 ≤ 18*radio m := by
  have hr : 0<radio m := by unfold radio;omega
  have z : cuota m ^2 ≤ 18*radio m := Nat.sqrt_le' _
  have e : 4≤cuota m := Nat.le_sqrt.mpr (by omega)
  refine ⟨e,?_,z⟩
  by_contra! h
  have f := Nat.pow_le_pow_left h 2
  nlinarith only [f,z,Nat.zero_le (radio m)]

theorem localiza (hm : 3≤m) (hb : 0<B) (ha : inicio m H J≤A)
    (hn : 3^J ∣ N) (he : Mayor m B H J A N) :
    ∃ r, 0<r ∧ r<m ∧ ∃ h≤H, ∃ L≤J, iterar h m=iterar L r := by
  by_contra neg
  have p : Piso m H J (radio m) := by
    intro i hi _ L hl r hr er
    by_contra! v
    exact neg ⟨r,hr,by unfold radio at v;omega,i,hi,L,hl,er.symm⟩
  obtain ⟨_,hq,ht⟩ := limites hm
  have f := proporcional p hq hb ha hn
  have g := Nat.mul_le_mul_right N ht
  have r : 0<radio m := by unfold radio;omega
  unfold Mayor at he
  have d := Nat.mul_lt_mul_of_pos_left he r
  linarith only [f,g,d]

theorem baja (hm : 3≤m) (hb : 0<B) (h : Prueba m B) : Precio.Baja m := by
  obtain ⟨H,J,_,e⟩ := h
  obtain ⟨r,a,b,i,_,L,_,f⟩ := localiza hm hb (Nat.le_refl _) dvd_rfl e
  exact ⟨r,a,b,QuinceMenos.encuentro f⟩

theorem llena (hm : 3≤m) (hb : 0<B) (h : LlegaA1 m) : Prueba m B := by
  obtain ⟨i,e⟩ := h
  obtain ⟨k,a|a⟩ := ColaCeros.abreviado i m
  · obtain ⟨j,hj⟩ := dos (show 1<m by omega) ⟨k,a.trans e⟩
    have hq := (limites hm).1
    have f (t : ℕ) : Visita 3 (cuota m) m B j 1 (inicio m j 1 + t) := by
      obtain ⟨l,d,u,D,c,s,M,b,p,g,z⟩ :=
        total (show 1<m by omega) hj (Nat.le_refl _) hb (show 0<1 by decide) (inicio m j 1 + t)
      exact ⟨l,d,u,D,c,s,M,b,p,g,z.trans_le (Nat.mul_le_mul_right _ hq)⟩
    refine ⟨j,1,by decide,?_⟩
    simp [Mayor,casos,lista,f]
  · omega

theorem ley (hb : 0<B) :
    LeyDeOmar ↔ ∀ m, 3≤m → Prueba m B := by
  constructor
  · intro h m hm
    exact llena hm hb (ley_implica_collatz h _ (by omega))
  · intro h m hm
    rcases Nat.eq_or_lt_of_le hm with e|e
    · subst m
      exact ⟨1,by decide,by decide,QuinceMenos.encuentro (i:=1) (j:=0) rfl⟩
    · exact baja e hb (h _ e)

theorem padres (hb : 0<B) :
    Collatz ↔ ∀ m, MF≤m → m%MF ∈ QuinceMenos.pendientes → Prueba m B := by
  constructor
  · intro h m hm _
    have g : 3≤m := le_trans (by decide : 3≤MF) hm
    exact llena g hb (h m (by omega))
  · intro z x hx
    obtain ⟨m,hm,e,_⟩ := Raices.existe hx
    have d : m=1 := by
      by_contra! g
      have p := hm.1
      obtain ⟨a,b⟩ := Raices.obligado hm (by omega)
      have k : 3≤m := le_trans (by decide : 3≤MF) a
      obtain ⟨r,hr,hi,he⟩ := baja k hb (z _ a b)
      exact hi.not_ge (hm.2 r hr he)
    exact (llega_a_1_iff x).mpr (by rwa [d] at e)

end LeyMayoritaria
#print axioms LeyMayoritaria.localiza
#print axioms LeyMayoritaria.ley
#print axioms LeyMayoritaria.padres
