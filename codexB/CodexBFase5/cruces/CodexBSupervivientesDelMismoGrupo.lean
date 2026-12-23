import CodexBUnaUvePorFecha

/- Codex B · Muchos mínimos genuinos de la red de las 39
   plantillas pasan a pertenecer a una misma componente de la
   red de 44. En ella, como máximo uno puede seguir siendo mínimo. -/
namespace CodexBSupervivientesDelMismoGrupo
open Salidas (iterar)
open CodexBEncuentroDieciseis (viajero grande)
open CodexBRedDeOmar (Misma Minima simetrica)
open CodexBRedDePlazo (grupo minimo)
open CodexBCrecimientoPorAltura (franja pertenece cardinal_entero)
open CodexBCrecimientoPorRadio (bola uno)
open CodexBPuntoComunDeLasUves (dentro conserva)
open CodexBUnaUvePorFecha (reduccion)
open Finset
open scoped Classical
attribute [local irreducible] Salidas.T iterar QuinceMenos.pendientes

noncomputable def quedan (x K : ℕ) :=
  (range (K+1)).filter (fun w=>viajero w ∧ grupo 44 x w ∧ Minima w)
noncomputable def nuevos (x K : ℕ) :=
  (quedan x K).filter (fun w=>¬minimo 44 w)
def R (n : ℕ) := 44*(n+1)

variable {x y z w a b k n N K : ℕ} {s : Finset ℕ}

theorem guarda (u : ∀ w∈s, viajero w ∧ grupo 44 x w ∧ N<2^a*w ∧ w≤2^b*N) :
    #s≤#(quedan x (2^b*N))*(4*(28+b+a)) := by
  apply reduccion (a:=a) (fun w d=>(u w d).2.2)
  · exact fun v g=>Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp g).1)
  intro w d
  obtain ⟨p,r,_,l⟩ := u _ d
  obtain ⟨v,g,e,m⟩ := CodexBUnaUvePorFecha.minimo w
  have h : grupo 44 x v := .trans _ _ _ r (dentro (simetrica e))
  exact ⟨v,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (g.trans l)),
    (conserva e).mpr p,h,m⟩,e⟩

theorem uno_solo (x K : ℕ) : #(quedan x K)≤#(nuevos x K)+1 := by
  let s := (quedan x K).filter (minimo 44)
  have g : #s≤1 := by
    apply card_le_one.mpr
    intro y p z q
    obtain ⟨b,a⟩ := mem_filter.mp p
    obtain ⟨d,c⟩ := mem_filter.mp q
    have h := (mem_filter.mp b).2.2.1
    have t := (mem_filter.mp d).2.2.1
    exact le_antisymm (a _ (.trans _ _ _ (.symm _ _ h) t)) (c _ (.trans _ _ _ (.symm _ _ t) h))
  have e : #s + #(nuevos x K)=#(quedan x K) := card_filter_add_card_filter_not _
  omega

theorem cantidad (p : viajero x) (l : iterar 16 x≤N) :
    N^3 ≤ (103040000* #(quedan x (2^44*N)))^4*(iterar 16 x)^3 := by
  have u : #(franja x N)≤#(quedan x (2^44*N))*460 := guarda (a:=43) (fun _ v=>pertenece v)
  apply (cardinal_entero p l).trans
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)

theorem tachados (p : viajero x) (l : iterar 16 x≤N) :
    N^3 ≤ (103040000*(#(nuevos x (2^44*N))+1))^4*(iterar 16 x)^3 := by
  apply (cantidad p l).trans
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (uno_solo _ _)) _)

theorem por_radio (p : viajero x) (n : ℕ) :
    13^n≤116*10^n*(#(quedan x (2^R n*x))*(4*(29+2*R n))) := by
  obtain ⟨a,g⟩ := uno p n
  have u : #(bola {x} n) ≤ #(quedan x (2^R n*x))*(4*(28+R n+(R n+1))) := by
    apply guarda
    intro w h
    obtain ⟨q,_,c⟩ := g w h
    have l := CodexBSinRadioDeEncuentro.radio c le_rfl
    have t := CodexBSinRadioDeEncuentro.radio (CodexBCadenaDeRelevos.invierte c) le_rfl
    rw [mul_comm (n+1)] at l t
    change x≤2^R n*w at l
    have s := grande p
    exact ⟨q,CodexBCadenaDeRelevos.pertenece c,by rw [pow_succ',mul_assoc];omega,t⟩
  rw [show 29+2*R n=28+R n+(R n+1) by omega]
  exact a.trans (Nat.mul_le_mul_left _ u)

theorem arbitrarios (p : viajero x) (J : ℕ) :
    ∃ K, J < #(nuevos x K) := by
  let z := iterar 16 x
  let M := (103040000*(J+1))^4*z^3
  let n := z+M+1
  have h : M<n^3 := by
    have u : 0<n := by unfold n;omega
    have v : n≤n^3 := by simpa using Nat.pow_le_pow_right u (by decide : 1≤3)
    exact lt_of_lt_of_le (by unfold n;omega) v
  refine ⟨2^44*n,?_⟩
  by_contra! q
  apply h.not_ge
  exact (tachados p (N:=n) (by unfold n z;omega)).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.succ_le_succ q)) _))

end CodexBSupervivientesDelMismoGrupo
#print axioms CodexBSupervivientesDelMismoGrupo.cantidad
#print axioms CodexBSupervivientesDelMismoGrupo.tachados
#print axioms CodexBSupervivientesDelMismoGrupo.por_radio
#print axioms CodexBSupervivientesDelMismoGrupo.arbitrarios
