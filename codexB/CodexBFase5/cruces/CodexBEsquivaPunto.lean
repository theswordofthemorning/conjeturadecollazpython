import CodexBPositivoEstable

/- Codex B · Para un punto y no periódico distinto de 4 y 8 se
   exhibe un compañero mayor, a lo sumo 5y, que nunca visita y.
   La condición 3 ∤ b permitirá obtener densidad positiva. -/
namespace CodexBEsquivaPunto
open Salidas CodexBEntrada CodexBIdentidad CodexBClaseComun
open CodexBPositivoEstable IgualdadIdentitaria
variable {x y n k u t : ℕ}

def Evita (y x : ℕ) := Clase y x ∧ ¬hits y x

theorem parte (u k : ℕ) : iterar k (2^k*u)=u :=
  ((CodexBTrazo.nulo k).mpr rfl).1

theorem antes (h : hits (2^k*u) (2^k*t)) :
    (∃ i, t=2^i*u) ∨ hits (2^k*u) t := by
  obtain ⟨i,e⟩ := h
  rcases le_total i k with l|l
  · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [pow_add,mul_assoc,parte,mul_assoc,mul_left_comm] at e
    exact .inl ⟨i,Nat.mul_left_cancel (Nat.two_pow_pos a) e⟩
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [sumar,parte] at e
  exact .inr ⟨a,e⟩

theorem impar (p : u%2=1) (l : 1<u) (h : ¬Periodico (2^k*u)) :
    Evita (2^k*u) (2^k*T u) := by
  have v : iterar (k+1) (2^k*u)=T u := by rw [CodexBVisita.paso,parte]
  refine ⟨(shortcut _ _).mpr ⟨k,k+1,(parte _ _).trans v.symm⟩,fun r=>?_⟩
  rcases antes r with ⟨i,t⟩|⟨d,t⟩
  · have s : 2*T u=3*u+1 := by unfold T;split <;> omega
    have b : u∣3*u+1 := by rw [←s,t];exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    have c : u∣1 := (Nat.dvd_add_right (dvd_mul_left u 3)).mp b
    exact l.not_ge (Nat.le_of_dvd (by decide) c)
  exact h ⟨k+d,by rw [show k+d+1=k+1+d by omega,sumar,v,t]⟩

theorem cinco (d : ℕ) :
    iterar d 5=5 ∨ iterar d 5=8 ∨ iterar d 5=4 ∨ iterar d 5=2 ∨ iterar d 5=1 := by
  induction d with
  | zero => exact .inl rfl
  | succ d ih =>
    rw [CodexBVisita.paso]
    rcases ih with p|p|p|p|p <;> rw [p] <;> decide

theorem potencia (p : 8<2^k) : Evita (2^k) (2^k*5) := by
  have v := parte 1 k
  rw [mul_one] at v
  refine ⟨(shortcut _ _).mpr ⟨k+4,k,by rw [sumar,parte,v];rfl⟩,fun r=>?_⟩
  have r : hits (2^k*1) (2^k*5) := by simpa using r
  rcases antes r with ⟨i,t⟩|⟨d,t⟩
  · rw [mul_one] at t
    rcases i with _|i
    · omega
    rw [pow_succ] at t
    omega
  have := cinco d
  omega

theorem unidad (k : ℕ) (h : ¬3∣t) : ¬3∣2^k*t := by
  intro g
  have := Nat.prime_three.dvd_of_dvd_pow ((Nat.prime_three.dvd_mul.mp g).resolve_right h)
  omega

theorem testigo (v : 0<y) (h : ¬Periodico y) (a : y≠4) (b : y≠8) :
    ∃ t, y<t ∧ t≤5*y ∧ ¬3∣t ∧ Evita y t := by
  obtain ⟨k,u,r,rfl⟩ := Nat.exists_eq_two_pow_mul_odd v.ne'
  have e := Nat.odd_iff.mp r
  by_cases l : 1<u
  · have s : u<T u ∧ T u≤5*u ∧ ¬3∣T u := by unfold T;split <;> omega
    exact ⟨_,Nat.mul_lt_mul_of_pos_left s.1 (Nat.two_pow_pos k),
      by rw [mul_left_comm 5];exact Nat.mul_le_mul_left _ s.2.1,
      unidad k s.2.2,impar e l h⟩
  have d1 : u=1 := by omega
  subst u
  simp only [mul_one] at *
  have d : 8<2^k := by
    by_contra! g
    have f : k≤3 := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp g
    interval_cases k
    · exact h ⟨1,rfl⟩
    · exact h ⟨1,rfl⟩
    · exact a rfl
    · exact b rfl
  exact ⟨2^k*5,by omega,by rw [Nat.mul_comm],unidad k (by decide : ¬3∣5),potencia d⟩

end CodexBEsquivaPunto
#print axioms CodexBEsquivaPunto.antes
#print axioms CodexBEsquivaPunto.impar
#print axioms CodexBEsquivaPunto.potencia
#print axioms CodexBEsquivaPunto.testigo
