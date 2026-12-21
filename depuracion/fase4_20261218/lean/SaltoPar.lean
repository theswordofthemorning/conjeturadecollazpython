import PuertaPar

/- Un origen con s entradas impares. La entrada de fecha s+1 no
   admite un nuevo visitante. En s+2 basta uno de dos socios. -/
namespace RelojPar
open Salidas Reinicios
variable {s x u b D y v : ℕ}

theorem vecinos (p : x+1=2^(s+1)*u) :
    iterar (s+1) x=3*iterar (s+1) (x-1)+2 ∧
    iterar (s+1) (3*x+2)=3*iterar (s+1) x+2 := by
  have h : T (x-1)+1=2^s*u := by
    rw [pow_succ',mul_assoc] at p
    unfold T
    split <;> omega
  have q : 3*x+2+1=2^(s+1)*(3*u) := by rw [mul_left_comm,←p];omega
  have d := ImparesSocio.racha p
  have g := ImparesSocio.racha q
  have e : iterar (s+1) (x-1)+1=3^s*u := ImparesSocio.racha h
  rw [mul_left_comm,← d] at g
  rw [pow_succ',mul_assoc] at d
  omega

theorem dos_saltos {a c : ℕ} (p : b=3*a+2) (q : c=3*b+2) (e : b%2=0) :
    (b%4=0 → iterar 2 b=iterar 2 a) ∧
    (b%4=2 → iterar 2 b=iterar 2 c) := by
  simp only [iterar,T]
  constructor <;> intro g <;> split_ifs <;> omega

theorem resuelve (p : x+1=2^(s+1)*u) (r : u%2=1) (q : iterar D y=3*x+2) :
    let j := s+1
    (iterar j x%4=0 ∧ iterar (j+2) x=iterar (j+2) (x-1)) ∨
    (iterar j x%4=2 ∧ iterar (j+2) x=iterar (D+(j+2)) y) := by
  intro j
  have e : iterar j x%2=0 := by
    have d := ImparesSocio.racha p
    have g : 3^j%2=1 := by
      have h := Cota.impar u j r
      rw [Nat.mul_mod,r,mul_one,Nat.mod_mod] at h
      exact h
    have f : (iterar j x+1)%2=1 := by
      rw [d,Nat.mul_mod,g,r]
    omega
  have z := vecinos p
  obtain ⟨h,l⟩ := dos_saltos z.1 z.2 e
  by_cases b : iterar j x%4=0
  · exact Or.inl ⟨b, by rw [sumar j 2,sumar j 2]; exact h b⟩
  · have k : iterar j x%4=2 := by omega
    exact Or.inr ⟨k, by rw [sumar D (j+2),q,sumar j 2,sumar j 2]; exact l k⟩

theorem revierte (e : b%2=0) (q : b%3=2) (p : T b=T y) : b=y := by
  unfold T at p
  split_ifs at p <;> omega

theorem no_antes (p : b%2=0) (u : b%3=2) (g : x≤T b)
    (m : y<x) (q : iterar D y=T b) :
    ∃ d, D=d+1 ∧ iterar d y=b := by
  cases D with
  | zero => simp [iterar] at q; omega
  | succ D =>
    rw [sumar] at q
    exact ⟨D,rfl,(revierte p u q.symm).symm⟩

theorem nudo (h : 2 ≤ s) (p : x+1=2^s*u) (r : u%2=1) :
    iterar s x%2=0 ∧ iterar s x%3=2 ∧ x ≤ T (iterar s x) := by
  have c := ImparesSocio.racha p
  have b : iterar s x%2=0 := by
    have e := Cota.impar u s r
    rw [←c] at e
    omega
  have a : iterar s x%3=2 := by
    have q := dvd_trans (pow_dvd_pow 3 (show 1≤s by omega)) (dvd_mul_right (3^s) u)
    rw [pow_one,←c,Nat.dvd_iff_mod_eq_zero] at q
    omega
  have g : 2*2^s ≤ 3^s := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add,pow_add,← mul_assoc]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
  have f : 2*(x+1) ≤ iterar s x+1 := by
    rw [c,p,← mul_assoc]
    exact Nat.mul_le_mul_right _ g
  exact ⟨b,a,by unfold T; rw [ite_eq_left b];omega⟩

theorem anterior (h : 2 ≤ s) (p : x+1=2^s*u) (r : u%2=1)
    (m : y<x) (q : iterar D y=iterar (s+1) x) :
    ∃ d, D=d+1 ∧ iterar d y=iterar s x := by
  obtain ⟨e,u',a⟩ := nudo h p r
  rw [sumar] at q
  exact no_antes e u' a m q

set_option exponentiation.threshold 1800

def derecha (v : ℕ) := 459759+2^38*(3^359*v)

theorem lateral (v : ℕ) :
    0 < derecha v ∧ derecha v < origen 524287 373 v ∧
      iterar 22 (derecha v)=3*origen 524287 373 v+2 := by
  have e : derecha v=459759+2^22*(2^16*(3^359*v)) := by
    rw [derecha,←mul_assoc (2^22),←pow_add]
  refine ⟨by unfold derecha; positivity,?_,?_⟩
  · rw [derecha,origen,←mul_assoc  _ (3^359),←mul_assoc _ (3^373)]
    exact Nat.add_lt_add_of_lt_of_le (by decide) (Nat.mul_le_mul_right _ (by decide +kernel))
  rw [e,(alzar _ _ _).1,show iterar 22 459759=1572863 by decide +kernel,
    show peso 22 459759=15 by decide +kernel,origen]
  ring

theorem fecha (e : x=origen 524287 373 v) (h : 16≤s)
    (p : x+1=2^s*u) (r : u%2=1) :
    ∃ z, 0<z ∧ z<x ∧ (iterar (s+2) z=iterar (s+2) x ∨
           iterar (22+(s+2)) z=iterar (s+2) x) := by
  cases s with
  | zero => omega
  | succ s =>
    have g := lateral v
    rw [←e] at g
    rcases resuelve p r g.2.2 with a|a
    · have f : 1<x := by rw [e,origen];omega
      exact ⟨x-1,by omega,by omega,Or.inl a.2.symm⟩
    · exact ⟨derecha v,g.1,g.2.1,Or.inr a.2.symm⟩

#print axioms vecinos
#print axioms resuelve
#print axioms anterior
#print axioms lateral
#print axioms fecha
end RelojPar
