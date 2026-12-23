import CodexBPegaEnUnaUve
import CodexBMonotoniaDeRelojes

/- Codex B · Preparar una palabra cualquiera entre dos posiciones
   de la red. El origen se elige por congruencias exactas. -/
namespace CodexBUnTextoLibre
open Salidas (iterar T sumar)
open Reinicios (peso alzar)
open CodexBDosOrdenesUnPeso (fija)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {x y z i n m a b L d : ℕ}
set_option maxHeartbeats 1450000

def Texto (n x : ℕ) (f : ℕ → ℕ) := ∀ i<n, iterar i x%2=f i

theorem cruza (x a y b : ℕ) : ∃ n t, x+3^a*n=y+2^b*t := by
  obtain ⟨r,_,h⟩ := fija (q:=2^b) (by positivity) ((show Nat.Coprime 3 2 by decide).pow a b) x y
  have e : x+3^a*r+2^b*(3^a*y) ≡ y [MOD 2^b] := by
    rw [add_comm x]
    exact (show 3^a*r+x+2^b*(3^a*y) ≡ 3^a*r+x [MOD 2^b] from
      Nat.add_mul_mod_self_left _ _ _).trans h
  have g : y≤x+3^a*r+2^b*(3^a*y) := by
    have h₁ := Nat.le_mul_of_pos_left y (show 0<3^a by positivity)
    have h₂ := Nat.le_mul_of_pos_left (3^a*y) (show 0<2^b by positivity)
    omega
  obtain ⟨t,u⟩ := (Nat.modEq_iff_dvd' g).mp e.symm
  exact ⟨r+2^b*y,t,by rw [←u,Nat.add_sub_of_le g];ring⟩

theorem mueve (l : i≤d) (x n : ℕ) :
    iterar i (x+2^d*n) = iterar i x+2^(d-i)*(3^peso i x*n) ∧
    peso i (x+2^d*n)=peso i x := by
  have e : 2^d*n=2^i*(2^(d-i)*n) := by rw [←mul_assoc,←pow_add,Nat.add_sub_of_le l]
  rw [e,(alzar _ _ _).1,(alzar _ _ _).2,mul_left_comm (3^_)]
  exact ⟨rfl,rfl⟩

theorem conserva (x n t : ℕ) : Texto n (x+2^n*t) (fun i=>iterar i x%2) := by
  intro i l
  have h : 2∣2^(n-i) := by simpa only [pow_one] using Nat.pow_dvd_pow 2 (by omega : 1≤n-i)
  rw [(mueve l.le _ _).1]
  obtain ⟨r,e⟩ := h
  rw [e,mul_assoc,Nat.add_mul_mod_self_left]

theorem existe (n : ℕ) (f : ℕ → ℕ) (p : ∀ i<n, f i≤1) : ∃ x, Texto n x f := by
  induction n generalizing f with
  | zero => exact ⟨0,fun _ l=>by omega⟩
  | succ n ih =>
    obtain ⟨x,h⟩ := ih (fun i=>f (i+1)) (fun i l=>p _ (by omega))
    let a := f 0
    obtain ⟨r,t,e⟩ := cruza (iterar 1 a) (peso 1 a) x n
    refine ⟨a+2^1*r,?_⟩
    rintro (_|i) l
    · have := p 0 (by omega)
      unfold a
      rw [iterar,pow_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
    conv_lhs => rw [add_comm i,sumar,(alzar _ _ _).1,e,conserva x n t i (by omega)]
    exact h i (by omega)

theorem peso_exacto (m n : ℕ) : ∃ x, peso (m+n) x=m := by
  let f (i : ℕ) := if i<m then 1 else 0
  obtain ⟨x,h⟩ := existe (m+n) f (by intro i _;unfold f;split <;> omega)
  have e (i : ℕ) (l : i≤m+n) : peso i x=min i m := by
    induction i with
    | zero => rw [peso];omega
    | succ i ih =>
      rw [Cota.sumaPeso,show peso 1 (iterar i x) = iterar i x%2 by simp [peso],h i l,
        ih (by omega)]
      unfold f
      split <;> omega
  exact ⟨x,by rw [e _ le_rfl];omega⟩

theorem retro (p : z%3≠0) (d n : ℕ) (l : 4*n≤d) :
    ∃ x, x%3≠0 ∧ iterar d x=z ∧ peso d x=n := by
  induction n generalizing z d with
  | zero => exact ⟨2^d*z,CodexBPasoTernario.unidad _ p _,CodexBCopiasEnProgresion.quita _ _,
      CodexBUnImparEnFechaFija.ceros _ _⟩
  | succ n ih =>
    obtain ⟨y,u,a,b⟩ := CodexBMonotoniaDeRelojes.cuatro p
    obtain ⟨x,v,t,g⟩ := ih u (d-4) (by omega)
    refine ⟨x,v,?_⟩
    rw [show d=d-4+4 by omega,sumar,Cota.sumaPeso,t,a,b,g]
    exact ⟨rfl,rfl⟩

end CodexBUnTextoLibre
#print axioms CodexBUnTextoLibre.cruza
#print axioms CodexBUnTextoLibre.mueve
#print axioms CodexBUnTextoLibre.conserva
#print axioms CodexBUnTextoLibre.existe
#print axioms CodexBUnTextoLibre.peso_exacto
#print axioms CodexBUnTextoLibre.retro
