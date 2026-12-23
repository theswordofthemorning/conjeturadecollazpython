import CodexBResiduosDeLlegada

/- Codex B · Cualquier progresión aritmética positiva puede
   apuntar a cualquier entero unitario módulo tres. Se conservan
   el destino exacto y la posibilidad de retrasar el encuentro. -/
namespace CodexBCualquierProgresion
open Salidas (iterar sumar)
open CodexBEncuentroDieciseis (viajero)
open CodexBUnaSalida (sigue)
open CodexBCopiasEnProgresion (quita)
open CodexBPotenciasConOtroModulo (seleccion)
open CodexBProgresionDeLlegada (inicio)
open CodexBResiduosDeLlegada (sucesion)
open CodexBReglaDeEstados (Determina Cubre colapso)
open CodexBAlcanzaCadaViajero (unidad exacto)
open IgualdadIdentitaria (Collatz)
attribute [local irreducible] Salidas.T iterar Reinicios.peso QuinceMenos.pendientes
variable {x u M w : ℕ} {α : Type*} {f : ℕ → α}
set_option maxHeartbeats 1650000

theorem separa (p : 0<M) : ∃ d h q, 0<q ∧ Nat.Coprime 2 q ∧ Nat.Coprime 3 q ∧
    M=2^d*(3^h*q) := by
  obtain ⟨d,v,t,rfl⟩ := Nat.exists_eq_two_pow_mul_odd p.ne'
  obtain ⟨h,q,c,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (show v≠0 by intro r;rw [r,mul_zero] at p;omega) 3 (by decide)
  exact ⟨d,h,q,Nat.pos_of_ne_zero (by intro r;rw [r,mul_zero,mul_zero] at p;omega),
    (Nat.coprime_two_left.mpr t).of_dvd_right (dvd_mul_left _ _),
    (Nat.prime_three.coprime_iff_not_dvd).mpr c,rfl⟩

theorem potencias (p : 0<M) (e : u%3≠0) (x : ℕ) :
    ∃ d, ∀ B, ∃ n i, B ≤ i ∧ iterar d (x+M*n)=2^i*u := by
  obtain ⟨s,h,q,l,o,c,rfl⟩ := separa p
  obtain ⟨m,r,_,g⟩ := seleccion e l o c
  obtain ⟨a,k,⟨j,t⟩,b,f,v⟩ := sucesion l o c (inicio x s h q) m r
  refine ⟨j,?_⟩
  intro B
  obtain ⟨i,h₁,h₂⟩ := g a k (B+a) f v b
  have A : a≤2^i*u := by
    have u₁ : i<2^i := Nat.lt_pow_self (by decide)
    have u₂ := Nat.le_mul_of_pos_right (2^i) (show 0<u by omega)
    omega
  obtain ⟨n,h₃⟩ := (Nat.modEq_iff_dvd' A).mp h₂.symm
  obtain ⟨z,h₄⟩ := t n
  exact ⟨z,i,by omega,by rw [h₄];omega⟩

theorem alcanza (p : 0<M) (e : u%3≠0) (x B N : ℕ) :
    ∃ n j, B<n ∧ N<j ∧ iterar j (x+M*n)=u := by
  obtain ⟨d,g⟩ := potencias p e (x+M*(B+1))
  obtain ⟨n,i,l,f⟩ := g (N+1)
  exact ⟨B+1+n,d+i,by omega,by omega,by rw [mul_add,←add_assoc,sumar,f,quita]⟩

def sub (x M : ℕ) := {y | ∃ n, y=x+589824*(M*n)}

theorem dirige (p : viajero x) (t : 0<M) (q : viajero w) (B N : ℕ) :
    ∃ n m, B<n ∧ N<m ∧ sigue^[m] (x+589824*(M*n))=w := by
  obtain ⟨n,j,b,l,e⟩ := alcanza (Nat.mul_pos (by decide : 0<589824) t) (unidad q) x B (45*(N+1))
  rw [mul_assoc] at e
  have r : viajero (x+589824*(M*n)) := by unfold viajero;rw [Nat.add_mul_mod_self_left];exact p
  obtain ⟨m,d,_,g⟩ := exacto r q e l.le
  exact ⟨n,m,b,d,g⟩

theorem completa (p : viajero x) (t : 0<M) : Cubre (sub x M) := by
  intro N w q
  obtain ⟨n,m,_,d,g⟩ := dirige p t q 0 N
  exact ⟨_,⟨n,rfl⟩,by unfold viajero;rw [Nat.add_mul_mod_self_left];exact p,m,d,g⟩

theorem muro (p : viajero x) (t : 0<M) (h : Determina f)
    (a : ∀ n, f (x+589824*(M*n))=f x) (q : viajero w) : f w=f 159 := by
  apply colapso (completa p t) h _ q
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
  exact (a i).trans (a j).symm

theorem decision (p : viajero x) (t : 0<M) :
    Collatz ↔ ∀ n, ∃ m, sigue^[m] (x+589824*(M*n))=159 := by
  rw [CodexBReglaDeEstados.una_clase (completa p t)]
  constructor
  · intro g n
    exact g _ ⟨n,rfl⟩ (by unfold viajero;rw [Nat.add_mul_mod_self_left];exact p)
  rintro a _ ⟨n,rfl⟩ _
  exact a n

end CodexBCualquierProgresion
#print axioms CodexBCualquierProgresion.separa
#print axioms CodexBCualquierProgresion.potencias
#print axioms CodexBCualquierProgresion.alcanza
#print axioms CodexBCualquierProgresion.dirige
#print axioms CodexBCualquierProgresion.completa
#print axioms CodexBCualquierProgresion.muro
#print axioms CodexBCualquierProgresion.decision
