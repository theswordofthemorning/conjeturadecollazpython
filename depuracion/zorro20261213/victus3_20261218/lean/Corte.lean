import RedBase

/-! Red de prefijos finitos. El reloj se detiene en el primer sitio
sin representante de fecha ≤h dentro de t<N. No se usa aquí ninguna
hipótesis sobre la cobertura de los enteros o el destino de la órbita. -/
namespace Corte
open Salidas IdentidadBase RedBase
open scoped Classical
noncomputable section

def En (N h y : Nat) := ∃ t, t<N ∧ Visita h t y
def paso (N h y : Nat) := if En N h y then T y else y

def andar (N h : Nat) : Nat → Nat → Nat
  | 0,x => x
  | i+1,x => andar N h i (paso N h x)

inductive Juntos (N h : Nat) : Nat → Nat → Prop where
  | refl (a) : Juntos N h a a
  | une {a b} : a<N → b<N → Arista (h+1) a b → Juntos N h a b
  | sim {a b} : Juntos N h a b → Juntos N h b a
  | trans {a b c} : Juntos N h a b → Juntos N h b c → Juntos N h a c

def Cruce (N h x y : Nat) :=
  ∃ i j, andar N h i x = andar N h j y

variable {N h x y z a b : Nat}

theorem sumar_reloj (i j x : Nat) :
    andar N h (i+j) x = andar N h j (andar N h i x) := by
  induction i generalizing x with
  | zero => simp [andar]
  | succ i ih => rw [Nat.succ_add,andar,ih]; rfl

theorem Cruce.trans (l : Cruce N h x y) (r : Cruce N h y z) :
    Cruce N h x z := by
  obtain ⟨i,j,e⟩ := l
  obtain ⟨k,s,f⟩ := r
  refine ⟨i+k,s+j,?_⟩
  rw [sumar_reloj,e,← sumar_reloj,Nat.add_comm j k,sumar_reloj,f,← sumar_reloj]

theorem recorre (i : Nat) (p : ∀ j, j<i → En N h (iterar j x)) :
    andar N h i x = iterar i x := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    have e : En N h x := p 0 (by omega)
    rw [andar,paso,if_pos e,iterar]
    exact ih fun j hj => p (j+1) (by omega)

theorem inicial (ha : a<N) {i : Nat} (hi : i≤h+1) :
    andar N h i (X a) = iterar i (X a) :=
  recorre i fun j hj => ⟨a,ha,j,by omega,rfl⟩

theorem conserva (e : Juntos N h a b) : Cruce N h (X a) (X b) := by
  induction e with
  | refl a => exact ⟨0,0,rfl⟩
  | une ha hb f =>
    obtain ⟨i,j,hi,hj,g⟩ := f
    exact ⟨i,j,by rw [inicial ha hi,inicial hb hj,g]⟩
  | sim _ ih =>
    obtain ⟨i,j,s⟩ := ih
    exact ⟨j,i,s.symm⟩
  | trans _ _ l r => exact l.trans r

theorem contacto (ha : a<N) (hb : b<N) (p : Visita (h+1) a z) (q : Visita (h+1) b z) :
    Juntos N h a b := by
  obtain ⟨i,u,e⟩ := p
  obtain ⟨j,v,f⟩ := q
  exact .une ha hb ⟨i,j,u,v,e.trans f.symm⟩

theorem rastro (ha : a<N) (h i : Nat) :
    ∃ b, b<N ∧ Juntos N h a b ∧ Visita (h+1) b (andar N h i (X a)) := by
  induction i with
  | zero => exact ⟨a,ha,.refl a,0,Nat.zero_le _,rfl⟩
  | succ i ih =>
    obtain ⟨b,hb,e,v⟩ := ih
    rw [sumar_reloj,andar,andar,paso]
    split
    · rename_i p
      obtain ⟨c,hc,j,hj,q⟩ := p
      have u : Juntos N h b c := contacto hb hc v ⟨j,by omega,q⟩
      refine ⟨c,hc,.trans e u,j+1,by omega,?_⟩
      rw [sumar,q]
      rfl
    · exact ⟨b,hb,e,v⟩

theorem exacta (ha : a<N) (hb : b<N) :
    Juntos N h a b ↔ Cruce N h (X a) (X b) := by
  refine ⟨conserva,?_⟩
  rintro ⟨i,j,e⟩
  obtain ⟨c,hc,p,r⟩ := rastro ha h i
  obtain ⟨d,hd,q,s⟩ := rastro hb h j
  rw [e] at r
  exact .trans (.trans p (contacto hc hd r s)) (.sim q)

theorem fijo (hz : ¬ En N h z) (i : Nat) : andar N h i z = z := by
  induction i with
  | zero => rfl
  | succ i ih => rw [andar,paso,if_neg hz,ih]

theorem salida_unica (e : Juntos N h a b) {i j : Nat}
    (u : andar N h i (X a) = x) (v : andar N h j (X b) = y)
    (hx : ¬ En N h x) (hy : ¬ En N h y) : x = y := by
  have p : Cruce N h x (X a) := ⟨0,i,u.symm⟩
  have q : Cruce N h (X b) y := ⟨j,0,v⟩
  obtain ⟨k,l,r⟩ := (p.trans (conserva e)).trans q
  rwa [fijo hx,fijo hy] at r

def arbol : Nat → Nat → List Nat
  | 0,z => [z]
  | j+1,z => z :: (arbol j (2*z) ++ arbol j ((2*z-1)/3))

theorem largo (j z : Nat) : (arbol j z).length + 1 = 2^(j+1) := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    rw [arbol,List.length_cons,List.length_append,Nat.pow_succ]
    have := ih (2*z)
    have := ih ((2*z-1)/3)
    omega

theorem inversos {i j : Nat} (hi : i≤j) (e : iterar i x = z) :
    x ∈ arbol j z := by
  induction j generalizing i z with
  | zero =>
    rw [show i=0 by omega,iterar] at e
    simp [arbol,e]
  | succ j ih =>
    rw [arbol,List.mem_cons,List.mem_append]
    cases i with
    | zero => exact .inl e
    | succ i =>
      rw [sumar,iterar,iterar] at e
      unfold T at e
      right
      split at e
      · left; exact ih (by omega : i≤j) (by omega)
      · right; exact ih (by omega : i≤j) (by omega)

theorem lista_temprana (j z : Nat) :
    ∃ l : List Nat, l.length + 1 = 2^(j+1) ∧
      ∀ t i, i≤j → iterar i (X t)=z → t∈l := by
  refine ⟨(arbol j z).map (fun n => n/1594323),?_,?_⟩
  · rw [List.length_map,largo]
  · intro t i hi e
    exact List.mem_map.mpr ⟨X t,inversos hi e,by unfold X; omega⟩

#print axioms exacta
#print axioms salida_unica
#print axioms lista_temprana
end
end Corte
