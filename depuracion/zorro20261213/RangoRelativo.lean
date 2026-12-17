/- En una órbita sin repetición dos certificados de encuentro dan
   la misma diferencia de pares. La cota vale para todas las trazas. -/
import AlternativaTerminal
namespace ParesRelativos
open Salidas CaminoTerminal TerminalesHuella
variable {x y t i j u v k : Nat} {f : Nat → Nat}

theorem unico (g : ¬Repite x) (a : iterar i x=iterar j y) (b : iterar u x=iterar v y) :
    i+v=u+j ∧ pares x i+pares y v=pares x u+pares y j := by
  have d : iterar (i+v) x=iterar (u+j) x := by
    rw [sumar,sumar,a,b,← sumar,← sumar,Nat.add_comm j v]
  have e : i+v=u+j := by
    rcases Nat.lt_trichotomy (i+v) (u+j) with p|p|p
    · exact False.elim (g ⟨_,_,p,d⟩)
    · exact p
    exact False.elim (g ⟨_,_,p,d.symm⟩)
  have w := congrArg (pares x) e
  rw [suma,suma,a,b] at w
  have h := congrArg (pares y) (Nat.add_comm j v)
  rw [suma,suma] at h
  exact ⟨e,by omega⟩

theorem cota (g : ¬Repite x) (a : iterar i x=iterar j y) (d : Ventaja x y k) :
    pares y j+k≤pares x i := by
  obtain ⟨u,v,b,h⟩ := d
  have := (unico g a b).2
  omega

theorem presupuesto (g : ¬Repite x) (t : Nat) :
    ∃ M, ∀ k, Ventaja x t k → k≤M := by
  by_cases r : ∃ i j, iterar i x=iterar j t
  · obtain ⟨i,j,p⟩ := r
    exact ⟨pares x i,fun _ z => by have := cota g p z; omega⟩
  exact ⟨0,fun _ ⟨i,j,h,_⟩ => False.elim (r ⟨i,j,h⟩)⟩

theorem uniforme (g : ¬Repite x) (n : Nat) :
    ∃ M, ∀ t k, t≤n → Ventaja x t k → k≤M := by
  induction n with
  | zero =>
    obtain ⟨M,h⟩ := presupuesto g 0
    exact ⟨M,fun t i e => by rw [show t=0 by omega]; exact h i⟩
  | succ n ih =>
    obtain ⟨b,u⟩ := ih
    obtain ⟨a,v⟩ := presupuesto g (n+1)
    refine ⟨b+a,fun t k h p => ?_⟩
    rcases Nat.eq_or_lt_of_le h with rfl|r
    · have := v k p; omega
    have := u t k (by omega) p
    omega

theorem escapanTodas (g : ¬Repite x) (n : Nat) :
    ∃ M, ∀ f, Traza x f → ∀ k, M≤k → n<f k := by
  obtain ⟨M,p⟩ := uniforme g n
  refine ⟨M+1,fun f r k h => ?_⟩
  exact Nat.lt_of_not_ge fun u => Nat.not_lt_of_ge (p _ k u (prefijo r k)) h

theorem visita (r : Ruta (iterar k x) t) : Ventaja x t (pares x k) :=
  componer (show Ventaja x (iterar k x) (pares x k) from ⟨k,0,rfl,by simp [pares]⟩) (ruta r)

theorem hojas (g : ¬Repite x) (n : Nat) :
    ∃ M, ∀ i t, M≤pares x i → Ruta (iterar i x) t → n<t := by
  obtain ⟨M,h⟩ := uniforme g n
  refine ⟨M+1,fun i t r z => ?_⟩
  exact Nat.lt_of_not_ge fun u => Nat.not_lt_of_ge (h _ _ u (visita z)) r

theorem suficientes (x n : Nat) : ∃ i, n≤pares x i := by
  induction n with
  | zero => exact ⟨0,Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨i,h⟩ := ih
    obtain ⟨F,⟨r,v,g,_,b⟩,u⟩ := VecinasPrefijo.existe (iterar i x)
    have z := Triangulo.racha _ _ _ g
    have t : iterar r (iterar i x)%2=0 := by omega
    refine ⟨i+(r+1),?_⟩
    rw [suma,suma]
    simp only [pares,t,if_true]
    omega

theorem permanencia (g : ¬Repite x) (n : Nat) :
    ∃ M, ∀ i t, M≤i → Ruta (iterar i x) t → n<t := by
  obtain ⟨m,h⟩ := hojas g n
  obtain ⟨M,z⟩ := suficientes x m
  refine ⟨M,fun i t p w => h i t ?_ w⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le p
  rw [suma]
  omega

theorem retorno (p : 0<x) : Repite x ↔ ∃ n, ∀ M, ∃ i t,
    M≤i ∧ Hoja (iterar i x) t ∧ t≤n := by
  constructor
  · intro r
    obtain ⟨n,h⟩ := CaminoTerminal.finita r
    refine ⟨n,fun M => ?_⟩
    obtain ⟨t,w⟩ := hay (positivo p M)
    exact ⟨M,t,Nat.le_refl _,w,Nat.le_trans (RelojFuente.limite (positivo p M) w.1) (h M)⟩
  rintro ⟨n,h⟩
  apply Classical.byContradiction
  intro g
  obtain ⟨M,u⟩ := permanencia g n
  obtain ⟨i,t,z,a,b⟩ := h M
  exact Nat.not_le_of_lt (u i t z a.1) b

end ParesRelativos
#print axioms ParesRelativos.permanencia
#print axioms ParesRelativos.retorno
#print axioms ParesRelativos.unico
#print axioms ParesRelativos.escapanTodas
#print axioms ParesRelativos.hojas
