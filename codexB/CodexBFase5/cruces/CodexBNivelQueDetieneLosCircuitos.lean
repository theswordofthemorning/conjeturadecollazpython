import CodexBSiElCircuitoSeRealiza
import CodexBReduccionPorVueltas

/- Codex B · R230. Sin un circuito recurrente expansivo a una
   resolución b, toda cola contiene una visita baja con una
   cota que sólo depende de b. El orden de los cuantificadores
   distingue ausencia de fugas y finitud de clases. -/
namespace CodexBNivelQueDetieneLosCircuitos
open Salidas (iterar)
open CodexBTodasLasUniones (Sitio)
open CodexBOchoFilas (U)
open CodexBPalabrasDeCincoLetras (tiempo avanza cotas suma)
open CodexBCincoPorCuatro (cantidad)
open CodexBMinimosPorDibujo (pasa mantiene vuelta paso)
open CodexBCircuitoQueInsiste (Circuito Cola fija cerrada)
open CodexBCircuitosSinLimiteDeLetras (Escapa todos)
open CodexBMismoViajeEnCincoLetras (entrada entra)
open CodexBEntrada (Repite clase fuga)
open CodexBReduccionPorVueltas (SinFugas)
open IgualdadIdentitaria (Identicos identicos_trans)
attribute [local irreducible] Salidas.T iterar Reinicios.peso QuinceMenos.pendientes
variable {w i j b : ℕ}
set_option maxHeartbeats 1450000

def tope (b : ℕ) := 16^cantidad b
def Corta (b : ℕ) := ∀ w, Sitio w → ¬Circuito w b

theorem regresa (p : Sitio w) (f : ¬Circuito w b) (N : ℕ) :
    ∃ i, N ≤ i ∧ U^[i] w≤tope b := by
  obtain ⟨n,t⟩ := fija p (b+1)
  let L := max n N
  have c := cerrada p L
  have a : (Cola w L).Nonempty := ⟨_,L,le_rfl,rfl⟩
  obtain ⟨x,d,r,v,k,e,s⟩ := vuelta c a b
  obtain ⟨i,l,u⟩ := r.1
  refine ⟨i,(le_max_right ..).trans l,?_⟩
  rw [u]
  by_contra! g
  apply f
  refine ⟨_,_,_,v,k,e,s,?_,fun m=>?_⟩
  · apply CodexBErrorDeOchoUnidades.circuito _ v _ e
    · intro j
      have z := (mantiene c r j).1
      exact ⟨c.sitios z,(paso c z b).2.2⟩
    exact (Nat.pow_le_pow_right (by decide : 0<16) k).trans_lt g
  have q := (mantiene c r m).1
  refine ⟨c.sitios q,(paso c q b).2.1,t _ ?_⟩
  obtain ⟨j,k₀,u₀⟩ := q
  exact ⟨j,(le_max_left ..).trans k₀,u₀⟩

theorem tiempo_estricto (w : ℕ) : StrictMono (tiempo w) := by
  intro i j l
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l.le
  rw [suma]
  have := (cotas (U^[i] w) d).1
  omega

theorem misma_fuga : ¬Repite w ↔ Escapa w := by
  constructor
  · intro h i j e
    apply (tiempo_estricto w).injective
    apply fuga.mp h
    change iterar (tiempo w i) w = iterar (tiempo w j) w
    rwa [avanza,avanza]
  intro g r
  obtain ⟨M,k⟩ := CodexBPesoDeUnaOrbitaAcotada.acota r
  obtain ⟨N,u⟩ := CodexBCircuitosSinLimiteDeLetras.sale g (M+1)
  have a := k (tiempo w N)
  rw [avanza] at a
  exact Nat.not_succ_le_self _ ((u N le_rfl).trans a)

theorem cada_nivel (p : Sitio w) : ¬Repite w ↔ ∀ b, Circuito w b := by
  refine ⟨fun h=>todos p (misma_fuga.mp h),fun h r=>?_⟩
  obtain ⟨M,k⟩ := CodexBPesoDeUnaOrbitaAcotada.acota r
  obtain ⟨i,_,u⟩ := CodexBSiElCircuitoSeRealiza.supera p (h M) 0
  have a := k (tiempo w i)
  rw [avanza] at a
  have z : M<2^M := Nat.lt_pow_self (by decide)
  omega

theorem individual (p : Sitio w) : Repite w ↔ ∃ b, ¬Circuito w b := by
  rw [←not_forall,←cada_nivel p,not_not]

theorem sin_fugas : SinFugas ↔ ∀ w, Sitio w → ∃ b, ¬Circuito w b := by
  constructor
  · exact fun f _ p=>(individual p).mp (f _ (CodexBInduccionEnCincoLetras.positivo p))
  intro f x h
  obtain ⟨p,g⟩ := entra h
  exact (clase g).mpr ((individual p).mpr (f _ p))

theorem finitas (h : Corta b) : CodexBRepresentantesFinitos.Finitas := by
  refine ⟨tope b,fun x q=>?_⟩
  obtain ⟨p,g⟩ := entra q
  obtain ⟨i,_,a⟩ := regresa p (h _ p) 0
  exact ⟨_,CodexBInduccionEnCincoLetras.positivo (CodexBPalabrasDeCincoLetras.mantiene p i),
    a,identicos_trans g (CodexBCincoPosiciones.mismo _ _)⟩

end CodexBNivelQueDetieneLosCircuitos
#print axioms CodexBNivelQueDetieneLosCircuitos.regresa
#print axioms CodexBNivelQueDetieneLosCircuitos.misma_fuga
#print axioms CodexBNivelQueDetieneLosCircuitos.cada_nivel
#print axioms CodexBNivelQueDetieneLosCircuitos.individual
#print axioms CodexBNivelQueDetieneLosCircuitos.sin_fugas
#print axioms CodexBNivelQueDetieneLosCircuitos.finitas

