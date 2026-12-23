import CodexBSeccionDeLaRed

/- Codex B · El tiempo que sí transcurre entre las marcas.
   Biyección ordenada de fechas. Se identifican los periodos
   fundamentales siempre que haya un ciclo. -/
namespace CodexBRelojDeMarcas
open Salidas (iterar sumar)
open CodexBEncuentroDieciseis (viajero)
open CodexBUnaSalida (sigue enlaza)
open CodexBRedFuncional (mantiene)
open CodexBSeccionDeLaRed
open CodexBEntrada (Periodico)
attribute [local irreducible] Salidas.T iterar Reinicios.peso QuinceMenos.pendientes
variable {w m n h j : ℕ}
set_option maxHeartbeats 1400000

noncomputable def reloj (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => largo w+reloj (sigue w) n

theorem cotas (p : viajero w) (n : ℕ) : n≤reloj w n ∧ reloj w n≤45*n := by
  induction n generalizing w with
  | zero => rw [reloj];omega
  | succ n ih =>
    have := ih (enlaza p).1
    have := tramo p
    rw [reloj];omega

theorem crece (p : viajero w) : StrictMono (reloj w) := by
  apply strictMono_nat_of_lt_succ
  intro n
  induction n generalizing w with
  | zero => rw [reloj,reloj,reloj];exact (tramo p).1.trans_le (by omega)
  | succ n ih =>
    have h := ih (enlaza p).1
    simp only [reloj]
    exact Nat.add_lt_add_left h _

theorem avanza (p : viajero w) (n : ℕ) :
    iterar (reloj w n) (ultimo w)=ultimo (sigue^[n] w) := by
  induction n generalizing w with
  | zero => rw [reloj,iterar];rfl
  | succ n ih =>
    rw [reloj,sumar,retorno p,Function.iterate_succ_apply]
    exact ih (enlaza p).1

theorem todas (p : viajero w) (j : ℕ) :
    Marca (iterar j (ultimo w)) ↔ ∃ n, reloj w n=j := by
  constructor
  · induction j using Nat.strong_induction_on generalizing w with
    | h j ih =>
      intro g
      by_cases a : j=0
      · exact ⟨0,by rw [reloj,a]⟩
      have b : largo w≤j := by
        by_contra! t
        exact t.ne ((primero p (by omega) t.le).mp g)
      have r := (tramo p).1
      have e : j=largo w+(j-largo w) := by omega
      have f : Marca (iterar (j-largo w) (ultimo (sigue w))) := by
        rw [←retorno p,←sumar,←e]
        exact g
      obtain ⟨n,u⟩ := ih (j-largo w) (by omega) (enlaza p).1 f
      exact ⟨n+1,by rw [reloj,u,←e]⟩
  rintro ⟨n,rfl⟩
  exact ⟨_,(mantiene p n).1,(avanza p n).symm⟩

theorem vuelta (p : viajero w) :
    iterar h (ultimo w)=ultimo w ↔ ∃ n, reloj w n=h ∧ sigue^[n] w=w := by
  constructor
  · intro e
    obtain ⟨n,rfl⟩ := (todas p h).mp ⟨w,p,e.symm⟩
    exact ⟨n,rfl,(biyeccion (mantiene p n).1 p).mp ((avanza p n).symm.trans e)⟩
  rintro ⟨n,rfl,f⟩
  rw [avanza p n,f]

theorem ciclo (p : viajero w) : Periodico (ultimo w) ↔ ∃ n, 0<n ∧ sigue^[n] w=w := by
  constructor
  · rintro ⟨h,g⟩
    obtain ⟨n,e,f⟩ := (vuelta p).mp g
    have := (cotas p n).2
    exact ⟨n,by omega,f⟩
  rintro ⟨n,a,g⟩
  have l := (cotas p n).1
  exact ⟨reloj w n-1,(vuelta p).mpr ⟨n,by omega,g⟩⟩

theorem minimo (p : viajero w) :
    (∀ n, 0<n → n<m → sigue^[n] w≠w) ↔
    ∀ j, 0<j → j<reloj w m → iterar j (ultimo w)≠ultimo w := by
  constructor
  · intro a j r s t
    obtain ⟨n,rfl,b⟩ := (vuelta p).mp t
    have := (cotas p n).2
    exact a n (by omega) ((crece p).lt_iff_lt.mp s) b
  intro a n r s t
  exact a _ (r.trans_le (cotas p n).1) (crece p s) ((vuelta p).mpr ⟨n,rfl,t⟩)

end CodexBRelojDeMarcas
#print axioms CodexBRelojDeMarcas.cotas
#print axioms CodexBRelojDeMarcas.crece
#print axioms CodexBRelojDeMarcas.avanza
#print axioms CodexBRelojDeMarcas.todas
#print axioms CodexBRelojDeMarcas.vuelta
#print axioms CodexBRelojDeMarcas.ciclo
#print axioms CodexBRelojDeMarcas.minimo
