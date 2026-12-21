import PadrePar

/- Toda extensión binaria que se pide en esta barrera tiene una clase
   completa de parámetros positivos, con el paso ternario elegido. -/
namespace RelojPar
open Salidas Reinicios
set_option exponentiation.threshold 1000
variable {a b n B j : ℕ}

theorem congruencia (b k n : ℕ) (hk : k%2=1) :
    ∃ t < 2^n, 2^n ∣ b+k*t := by
  induction n with
  | zero => exact ⟨0,by decide,one_dvd _⟩
  | succ n ih =>
    obtain ⟨t,h,u,d⟩ := ih
    rw [pow_succ]
    rcases Nat.mod_two_eq_zero_or_one u with g|g
    · refine ⟨t,by omega,u/2,?_⟩
      rw [d,mul_assoc,show 2*(u/2)=u by omega]
    · refine ⟨t+2^n,by omega,(u+k)/2,?_⟩
      rw [mul_add,←add_assoc,d,mul_comm k,←mul_add,mul_assoc,show 2*((u+k)/2)=u+k by omega]

theorem clases (a n B : ℕ) : ∃ t < 2^n, ∀ q,
    2^n ∣ iterar 16 (origen a B (t+2^n*q)) + 1 := by
  have f (i : ℕ) : 3^i%2=1 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ,Nat.mul_mod,ih]
  obtain ⟨t,h,u,d⟩ := congruencia (iterar 16 a+1) _ n (f (peso 16 a+B))
  refine ⟨t,h,?_⟩
  intro q
  refine ⟨u+3^(peso 16 a+B)*q,?_⟩
  rw [(salida (a:=a) (B:=B) rfl).1,mul_add (2^n) u,←d]
  ring

def familia (a n B : ℕ) := ∃ t < 2^n, ∀ q,
  let x := origen a B (t+2^n*q)
  (∀ y < x, ∀ D, iterar D y = iterar (16+n) x → peso 16 a+B+n < peso D y) ∧
  (∀ y < x, ∀ j ≤ 16+n, ∀ D, iterar D y = iterar j x → peso j x+B < peso D y)

theorem para_todos (ha : 0 < a) (hw : 11 ≤ peso 16 a) (p : reserva a)
    (n B : ℕ) : familia a n B := by
  obtain ⟨t,h,u⟩ := clases a n B
  exact ⟨t,h,fun q => ⟨fun _ m _ r => ultima ha hw p rfl (u q) m r,
    fun _ m _ l _ r => antes ha hw p rfl (u q) m l r⟩⟩

theorem padre (n B : ℕ) : familia 65535 n B :=
  para_todos (by decide) (by decide +kernel) caso n B

theorem ejemplo :
    ∃ t < 2^373, ∀ q, ∀ y < 65535+589824*(3^371*(t+2^373*q)), ∀ D ≤ 762,
      iterar D y ≠ iterar 389 (65535+589824*(3^371*(t+2^373*q))) := by
  obtain ⟨t,l,p⟩ := padre 373 373
  refine ⟨t,l,?_⟩
  intro q y m D d e
  have h : origen 65535 373 (t+2^373*q) = 65535+589824*(3^371*(t+2^373*q)) := by
    rw [origen,show (373:ℕ)=371+2 by decide,pow_add 3]
    ring
  have c := p q
  dsimp only at c
  rw [h] at c
  have v := c.1 y m D e
  rw [show peso 16 65535=16 by decide +kernel] at v
  have := Cota.tope D y
  omega

#print axioms clases
#print axioms para_todos
#print axioms padre
#print axioms ejemplo
end RelojPar
