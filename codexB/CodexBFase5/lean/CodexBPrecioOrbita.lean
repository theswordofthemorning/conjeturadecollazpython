import CodexBPrimeraAcotada
import CodexBFijo

/- Codex B · En una trayectoria inyectiva la pendiente tiende a infinito.
   En una trayectoria con repetición puede hacerse tan pequeña como se pida.
   La prueba usa la cota de cola de fase 4. -/
namespace CodexBPrecioOrbita
open Salidas Reinicios Cota CodexBEntrada CodexBPrecioTecho CodexBFijo
variable {x y i j k l C : ℕ}

theorem lejos (u : Function.Injective (fun i=>iterar i x)) (R : ℕ) :
    ∃ k, ∀ j≥k, R≤iterar j x := by
  obtain ⟨k,h⟩ := LeyInversa.tarde u R
  refine ⟨k+1,?_⟩
  intro j l
  by_contra! t
  have := h _ t 0 j rfl
  omega

theorem uniforme (p : 0<x) (u : Function.Injective (fun i=>iterar i x)) :
    ∃ B, ∀ j, 2^j*iterar j x≤3^peso j x*B := by
  obtain ⟨k,h⟩ := lejos u (32^(9280*2))
  let B := 2^k*(2^k*x)
  let D := 2^k*(2*iterar k x)
  refine ⟨B+D,?_⟩
  intro j
  rcases lt_or_ge j k with l|l
  · have t := Nat.pow_le_pow_right (by decide : 0<2) l.le
    exact (Nat.mul_le_mul t ((CodexBReservaCaja.cota x j).trans
      (Nat.mul_le_mul_right _ t))).trans ((Nat.le_add_right B D).trans
        (Nat.le_mul_of_pos_left _ (by positivity)))
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  have m : PrimeraAfin.Inicial i (iterar k x) := by
    intro g t e
    rw [←sumar,←sumar] at e
    have q : k+g=k+i := u e
    omega
  have f := PrecioCamino.alta m (BasesPadres.positivo _ _ p) 2
    (fun a _=>by rw [←sumar];exact h _ (by omega))
  rw [mul_assoc,PrecioCamino.bruto] at f
  have z : 2^i*iterar i (iterar k x)≤3^peso i (iterar k x)*(2*iterar k x) := by
    linarith only [f]
  rw [sumar,sumaPeso,pow_add,pow_add,mul_assoc]
  calc
    _ ≤ 2^k*(3^peso i (iterar k x)*(2*iterar k x)) := Nat.mul_le_mul_left _ z
    _ = 3^peso i (iterar k x)*D := by unfold D;ring
    _ ≤ _ := Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by positivity)) (Nat.le_add_left _ _)

theorem sube (p : 0<x) (u : Function.Injective (fun i=>iterar i x)) (C : ℕ) :
    ∃ k, ∀ j≥k, 2^j*C<3^peso j x := by
  obtain ⟨B,v⟩ := uniforme p u
  obtain ⟨k,h⟩ := lejos u (C*B+1)
  refine ⟨k,?_⟩
  intro j l
  apply Nat.lt_of_mul_lt_mul_right (a:=B)
  rw [mul_assoc]
  exact (Nat.mul_lt_mul_of_pos_left (h j l) (by positivity)).trans_le (v j)

theorem cae (p : 0<x) (r : Repite x) (C : ℕ) :
    ∃ j, C*3^peso j x<2^j := by
  obtain ⟨a,l,g⟩ := r
  obtain ⟨m,h,v⟩ := vuelta_doble (BasesPadres.positivo _ _ p) (by omega : 0<l+1) g
  have b (n : ℕ) : iterar (a+m*n) x=iterar a x ∧
      2^n*3^peso (a+m*n) x≤3^peso a x*2^(m*n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ,←add_assoc,sumar _ m,ih.1,h,sumaPeso,ih.1,pow_add (3:ℕ),pow_succ (2:ℕ) n,
        pow_add (2:ℕ)]
      refine ⟨rfl,?_⟩
      rw [show 2^n*2*(3^peso (a+m*n) x*3^peso m (iterar a x))=
          2^n*3^peso (a+m*n) x*(2*3^peso m (iterar a x)) by ring,←mul_assoc (3^_)]
      exact Nat.mul_le_mul ih.2 v.le
  let n := C*3^peso a x
  refine ⟨a+m*n,Nat.lt_of_mul_lt_mul_left (a:=2^n) ?_⟩
  rw [mul_left_comm,pow_add]
  calc
    _ ≤ C*(3^peso a x*2^(m*n)) := Nat.mul_le_mul_left _ (b n).2
    _ = n*2^(m*n) := by unfold n;ring
    _ < 2^n*2^(m*n) := Nat.mul_lt_mul_of_pos_right (Nat.lt_two_pow_self) (by positivity)
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity))

theorem pierde (p : 0<x) (r : Repite x) : ∃ j, Pierde x j := by
  obtain ⟨j,h⟩ := cae p r 1
  exact ⟨j,iterar j x,0,BasesPadres.positivo _ _ p,rfl,.inl (by simpa [peso] using h)⟩

end CodexBPrecioOrbita

#print axioms CodexBPrecioOrbita.uniforme
#print axioms CodexBPrecioOrbita.sube
#print axioms CodexBPrecioOrbita.cae
#print axioms CodexBPrecioOrbita.pierde
