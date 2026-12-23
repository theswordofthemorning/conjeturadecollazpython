import CodexBFormaReducida
import RamaFinal

/- Codex B · C03 prohíbe un visitante entero afín menor en el
   centro de la rama impar. La forma reducida amplía la prohibición
   a las dos fechas libres acotadas. -/
namespace CodexBTestigosEnRacha
open Salidas Reinicios CodexBFormaReducida CodexBPendientesImpares Filter
open CodexBSeparacionImpar RamaImpar
variable {x y B D i j n s k r : ℕ}

theorem sin_recta (a : x%589824∈QuinceMenos.pendientes)
    (h : 2^(2+s)∣iterar 16 x+1) (p : 0<B)
    (o : ∀ n, y+B*n<x+9*2^(18+s)*n) :
    ¬Acotada x (9*2^(18+s)) y B := by
  intro z
  obtain ⟨d,b,q,rfl⟩ := Nat.exists_eq_two_pow_mul_odd p.ne'
  rw [mul_comm 9] at z
  have g := (exacta (by decide : Odd (9:ℕ)) q).mp z
  apply (limiteRatón a h o d).1
  intro t
  rw [mul_comm 9]
  exact (alinea g t).symm

theorem muchas (l : D≤k)
    (g : ∃ᶠ n:ℕ in atTop, Cita D (x+589824*2^k*n) (y+B*2^k*n)) :
    0<B ∧ Acotada x (589824*2^k) y (B*2^k) := by
  have t : ∃ᶠ n:ℕ in atTop, ∃ i j : Fin (D+1),
      iterar i.val (x+2^k*(589824*n))=iterar j.val (y+2^k*(B*n)) := by
    refine g.mono ?_
    rintro n ⟨i,a,j,b,e⟩
    exact ⟨⟨i,by omega⟩,⟨j,by omega⟩,by rw [mul_comm 589824,mul_assoc,
      mul_comm B (2^k),mul_assoc (2^k) B] at e;exact e⟩
  obtain ⟨i,f⟩ := frequently_exists.mp t
  obtain ⟨j,f⟩ := frequently_exists.mp f
  have v : i.val≤k := by omega
  have w : j.val≤k := by omega
  simp only [formula v,formula w] at f
  obtain ⟨e,u⟩ := rectas f
  constructor
  · by_contra! z
    rw [Nat.eq_zero_of_le_zero z,mul_zero,mul_zero] at u
    exact (by positivity : 0<2^(k-i.val)*(3^peso i.val x*589824)).ne' u
  refine ⟨D,fun n=>⟨i.val,by omega,j.val,by omega,?_⟩⟩
  rw [mul_comm 589824,mul_assoc,mul_comm B (2^k),mul_assoc (2^k) B,
    formula v,formula w,e,u]

attribute [local irreducible] iterar peso T QuinceMenos.pendientes

theorem elige (a : r∈QuinceMenos.pendientes) (D : ℕ) :
    ∃ u, u<2^(2+D) ∧ ∀ n,
      let x := r+589824*(u+2^(2+D)*n)
      x%589824∈QuinceMenos.pendientes ∧ 2^(2+D)∣iterar 16 x+1 := by
  have q : Odd (3^(peso 16 r+2) : ℕ) := (by decide : Odd (3:ℕ)).pow
  obtain ⟨u,v,h⟩ := divide q (iterar 16 r+1) (2+D)
  refine ⟨u,v,fun n=>?_⟩
  dsimp only
  constructor
  · have h := (CodexBTachaPadres.padres.2 r a).2
    rwa [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
  change 2^(2+D)∣iterar 16 (r+9*2^16*(u+2^(2+D)*n))+1
  rw [(alzarNueve _ _ _).1,mul_add,←add_assoc,add_right_comm,add_right_comm (iterar 16 r)]
  exact dvd_add h (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)

end CodexBTestigosEnRacha
#print axioms CodexBTestigosEnRacha.sin_recta
#print axioms CodexBTestigosEnRacha.muchas
#print axioms CodexBTestigosEnRacha.elige
