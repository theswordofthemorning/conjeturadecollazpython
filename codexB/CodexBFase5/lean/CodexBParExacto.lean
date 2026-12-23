import CodexBOptimoModular
import CodexBVentanaImpar

/- Codex B · El primer caso observado de empate tiene exactamente
   dos ganadores en toda la clase y durante toda racha impar posterior. -/
namespace CodexBParExacto
open Salidas Reinicios PrecioCamino PrecioInverso CodexBIntercepcion
open CodexBReservaPrecio CodexBVentanaImpar
variable {v z x y e i s : ℕ}

def X (v : ℕ) := 8361+2^16*v
def Y (v : ℕ) := 7535+3^10*v
def resto (i : ℕ) := (493708689*43691^i)%65536

theorem tabla : tope 16 10 7535=105071 := by decide +kernel

theorem diecisiete : ∀ i : Fin 17,
    (3^i.val*resto i.val)%65536=493708689%65536 ∧ resto i.val<65536 ∧
    (peso 16 (resto i.val)=i.val → i.val=9 ∨ i.val=10) := by
  decide +kernel

theorem diferencia (v : ℕ) :
    minimo 16 (Y v)=3^10*X v ∧ minimo 16 (Y v)+105071=2^16*Y v := by
  have u := CodexBIntercepcion.cota 16 10 7535 v
  rw [tabla] at u
  have g := menor 16 (X v)
  unfold X at g
  rw [bruto,(alzar _ _ _).1,(alzar _ _ _).2,show iterar 16 8361=7535 by decide +kernel,
    show peso 16 8361=10 by decide +kernel] at g
  unfold Y X
  omega

theorem dos (h : bruto 16 x=minimo 16 (Y v)) : x=X v ∨ x=3*X v := by
  rw [(diferencia v).1,bruto] at h
  let k := peso 16 x
  obtain ⟨a,l,t⟩ := diecisiete ⟨k,Nat.lt_succ_of_le (Cota.tope 16 x)⟩
  change (3^k*resto k)%65536=493708689%65536 at a
  have m : 3^k*x≡3^k*resto k [MOD 65536] := by
    change _%65536=_%65536
    rw [a]
    unfold k
    rw [h]
    unfold X
    omega
  have f : x≡resto k [MOD 65536] :=
    Nat.ModEq.cancel_left_of_coprime
      ((Nat.Coprime.pow_right k (by decide : Nat.Coprime 65536 3))) m
  have g : x%65536=resto k := f.trans (Nat.mod_eq_of_lt l)
  have j := (alzar 16 (x%65536) (x/65536)).2
  rw [show x%65536+2^16*(x/65536)=x from Nat.mod_add_div _ _,g] at j
  have b : k=9 ∨ k=10 := t j.symm
  change 3^k*x=_ at h
  rcases b with r|r <;> rw [r] at h <;> omega

theorem exactos (v x : ℕ) :
    (iterar 16 x=Y v ∧ bruto 16 x=minimo 16 (Y v)) ↔ x=X v ∨ x=3*X v := by
  refine ⟨fun g=>dos g.2,?_⟩
  rw [(diferencia v).1]
  rintro (rfl|rfl)
  · unfold X Y bruto
    rw [(alzar _ _ _).1,(alzar _ _ _).2,show iterar 16 8361=7535 by decide +kernel,
      show peso 16 8361=10 by decide +kernel]
    exact ⟨rfl,rfl⟩
  have g : 3*X v=25083+2^16*(3*v) := by unfold X;ring
  rw [g,bruto,(alzar _ _ _).1,(alzar _ _ _).2,show iterar 16 25083=7535 by decide +kernel,
    show peso 16 25083=9 by decide +kernel]
  unfold X Y
  exact ⟨by ring,by ring⟩

set_option maxHeartbeats 3000000 in
theorem intervalos : ∀ j : Fin 5, ∀ q : Fin (2^(j.val+1)),
    let h := j.val+1
    let z := 3^h*7536-(q.val+1)
    3^h*493708689+tope 16 (10+h) z<2^16*z := by
  decide +kernel

theorem estricto (p : 0<e) (h : RelojPar.banda e (Y v) z) :
    3^e*minimo 16 (Y v)<minimo 16 z := by
  have t := (diferencia v).2
  have j : 3^e*Y v≤z := by
    have a := h.1
    rw [mul_add,mul_one] at a
    have := Nat.pow_le_pow_left (show (2:ℕ)≤3 by decide) e
    omega
  by_cases u : 6≤e
  · obtain ⟨y,k,r⟩ := logrado 16 z
    have f := CodexBMaximo.techo 16 y
    rw [k,←r] at f
    have b : 3^6≤3^e := Nat.pow_le_pow_right (by decide) u
    have w := Nat.mul_le_mul_left (2^16) j
    have c := congrArg (fun y=>3^e*y) t
    linarith only [f,b,w,c]
  let m := 3^e*(Y v+1)-z
  have a := h.1
  have b := h.2
  have hm : 1≤m ∧ m≤2^e := by unfold m;omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  let l := 3^(k+1)*7536-m
  have r : 2^(k+1)≤3^(k+1) := Nat.pow_le_pow_left (by decide) _
  have eq : z=l+3^(10+(k+1))*v := by
    have g : z+m=3^(k+1)*(Y v+1) := by unfold m;exact Nat.add_sub_of_le b.le
    have w : 3^(k+1)*(Y v+1)=3^(k+1)*7536+3^(10+(k+1))*v := by
      unfold Y;rw [pow_add];ring
    unfold l
    rw [w] at g
    change 1≤m ∧ m≤2^(k+1) at hm
    omega
  have h' := intervalos ⟨k,by omega⟩ ⟨m-1,by dsimp only;omega⟩
  dsimp only at h'
  rw [Nat.sub_add_cancel hm.1] at h'
  change 3^(k+1)*493708689+tope 16 (10+(k+1)) l<2^16*l at h'
  have q := CodexBIntercepcion.cota 16 (10+(k+1)) l v
  rw [eq,(diferencia v).1]
  unfold X
  rw [pow_add _ 10 (k+1)] at q ⊢
  simp only [Nat.succ_eq_add_one]
  linarith only [h',q]

end CodexBParExacto

#print axioms CodexBParExacto.tabla
#print axioms CodexBParExacto.diecisiete
#print axioms CodexBParExacto.exactos
#print axioms CodexBParExacto.intervalos
#print axioms CodexBParExacto.estricto
