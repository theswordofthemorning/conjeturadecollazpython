import CodexBProgresionDeLlegada

/- Codex B · Las dos paridades generan todas las traslaciones
   sobre los factores coprimos con seis. La igualdad del incremento
   prescrito se mantiene en los pasos por la red de residuos. -/
namespace CodexBResiduosDeLlegada
open CodexBProgresionDeLlegada
variable {x M a k q r s h : ℕ}
set_option maxHeartbeats 1700000

def S (x M q h : ℕ) := {r : ℕ | ∃ a k, Abre x M q a k ∧ h≤k ∧ 3^h∣a+1 ∧ a%q=r}
def doble (q r : ℕ) := 2*r%q
def triple (q r : ℕ) := (3*r+1)%q

theorem cota (p : 0<q) (e : r∈S x M q h) : r<q := by
  obtain ⟨a,_,_,_,_,rfl⟩ := e
  exact Nat.mod_lt _ p

theorem finito (p : 0<q) (x M h : ℕ) : (S x M q h).Finite :=
  (Set.finite_Iio q).subset fun _ e=>cota p e

theorem base (e : Abre x M q a k) : a%q∈S x M q 0 :=
  ⟨a,k,e,Nat.zero_le _,by simp,rfl⟩

theorem divide (o : Nat.Coprime 2 q) (e : r∈S x M q 0) :
    ∃ s∈S x M q 0, doble q s=r := by
  obtain ⟨a,k,t,_,_,rfl⟩ := e
  obtain ⟨v,c,f⟩ := par o t
  exact ⟨_,base c,((Nat.mod_modEq v q).mul_left 2).trans f⟩

theorem multiplica (p : 0<q) (o : Nat.Coprime 2 q) (e : r∈S x M q 0) :
    doble q r∈S x M q 0 := by
  have f := finito p x M 0
  have u : S x M q 0 ⊆ doble q '' S x M q 0 := fun _ h=>divide o h
  have t := Set.eq_of_subset_of_ncard_le u (Set.ncard_image_le f) (f.image _)
  rw [t]
  exact ⟨_,e,rfl⟩

theorem impar_residuo (o : Nat.Coprime 2 q) (e : r∈S x M q h) :
    ∃ s∈S x M q (h+1), doble q s=triple q r := by
  obtain ⟨a,k,t,d,b,rfl⟩ := e
  obtain ⟨v,c,f,g⟩ := consecutivo o t d b
  exact ⟨v%q,⟨_,_,c,by omega,g,rfl⟩,((Nat.mod_modEq v q).mul_left 2).trans
    (f.trans (((Nat.mod_modEq a q).mul_left 3).add_right 1).symm)⟩

theorem salta (p : 0<q) (o : Nat.Coprime 2 q) (e : r∈S x M q 0) :
    triple q r∈S x M q 0 := by
  obtain ⟨s,⟨a,k,t,_,_,rfl⟩,f⟩ := impar_residuo o e
  rw [←f]
  exact multiplica p o (base t)

theorem inversa (p : 0<q) (o : Nat.Coprime 2 q) (c : Nat.Coprime 3 q)
    (e : r∈S x M q 0) : ∃ s∈S x M q 0, triple q s=r := by
  have H : Set.MapsTo (triple q) (S x M q 0) (S x M q 0) := fun _ h=>salta p o h
  have d : Set.InjOn (triple q) (S x M q 0) := by
    intro a f b g t
    have v : a ≡ b [MOD q] := Nat.ModEq.cancel_left_of_coprime c.symm
      (Nat.ModEq.add_right_cancel' 1 t)
    rwa [Nat.ModEq,Nat.mod_eq_of_lt (cota p f),Nat.mod_eq_of_lt (cota p g)] at v
  exact (((finito p x M 0).injOn_iff_bijOn_of_mapsTo H).mp d).surjOn e

theorem traslada (p : 0<q) (o : Nat.Coprime 2 q) (c : Nat.Coprime 3 q)
    (e : r∈S x M q 0) : (r+1)%q∈S x M q 0 := by
  obtain ⟨s,u,rfl⟩ := inversa p o c e
  obtain ⟨v,t,rfl⟩ := divide o u
  have f : doble q (triple q v)=(triple q (doble q v)+1)%q := by
    have a : 2*(triple q v) ≡ 3*(2*v)+1+1 [MOD q] := by
      rw [show 3*(2*v)+1+1=2*(3*v+1) by ring]
      exact (Nat.mod_modEq _ q).mul_left 2
    have b : triple q (doble q v) ≡ 3*(2*v)+1 [MOD q] :=
      (Nat.mod_modEq _ q).trans (((Nat.mod_modEq _ q).mul_left 3).add_right 1)
    exact a.trans (b.add_right 1).symm
  rw [←f]
  exact multiplica p o (salta p o t)

theorem todos (p : 0<q) (o : Nat.Coprime 2 q) (c : Nat.Coprime 3 q)
    (t : Abre x M q a k) (r : ℕ) : r%q∈S x M q 0 := by
  have u (n : ℕ) : (a+n)%q∈S x M q 0 := by
    induction n with
    | zero => simpa using base t
    | succ n ih =>
      rw [←Nat.add_assoc,←Nat.mod_add_mod]
      exact traslada p o c ih
  have d : a≤q*a := Nat.le_mul_of_pos_left a p
  have f := u (q*a+r-a)
  rwa [Nat.add_sub_of_le (by omega : a≤q*a+r),Nat.mul_add_mod] at f

theorem sucesion (p : 0<q) (o : Nat.Coprime 2 q) (c : Nat.Coprime 3 q)
    (t : Abre x M q a k) (h r : ℕ) : r%q∈S x M q h := by
  induction h generalizing r with
  | zero => exact todos p o c t r
  | succ h ih =>
    obtain ⟨s,g,f⟩ := inversa p o c (todos p o c t (2*r))
    have l := ih s
    rw [Nat.mod_eq_of_lt (cota p g)] at l
    obtain ⟨y,b,v⟩ := impar_residuo o l
    have m : y ≡ r [MOD q] := Nat.ModEq.cancel_left_of_coprime o.symm (v.trans f)
    have z : y=r%q := by rwa [Nat.ModEq,Nat.mod_eq_of_lt (cota p b)] at m
    rwa [←z]

end CodexBResiduosDeLlegada
#print axioms CodexBResiduosDeLlegada.divide
#print axioms CodexBResiduosDeLlegada.multiplica
#print axioms CodexBResiduosDeLlegada.inversa
#print axioms CodexBResiduosDeLlegada.traslada
#print axioms CodexBResiduosDeLlegada.todos
#print axioms CodexBResiduosDeLlegada.sucesion
