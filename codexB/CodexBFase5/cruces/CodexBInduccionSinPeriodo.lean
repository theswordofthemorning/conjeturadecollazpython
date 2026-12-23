import CodexBPizarraDeLaRuta

/- Codex B · No se fija periodo ni longitud de los tramos.
   Basta que arriba de una cota siempre se pueda elegir un dibujo
   cuyo menor representante baje en la unión de salida. -/
namespace CodexBInduccionSinPeriodo
open CodexBEncuentroDieciseis (viajero)
open CodexBUnaSalida (sigue punta corte)
open CodexBEntradaDeTodos (proyecta destino)
open CodexBRedFuncional (mantiene)
open CodexBPizarraDeLaRuta (Baja tachar)
open CodexBInventarioDeCiclos (lista finita)
open CodexBRepresentantesFinitos (Finitas)
open CodexBReduccionPorVueltas (SinFugas Acotada uniforme)
open CodexBRelojDeMarcas (reloj cotas)
open IgualdadIdentitaria (Identicos identicos_trans)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {w x y d B n N : ℕ}
set_option maxHeartbeats 1300000

def Pizarra (B : ℕ) := ∀ w, viajero w → B<punta w → ∃ d, 0<d ∧ Baja w d
def Visita (B : ℕ) := ∀ w, viajero w → ∃ n, punta (sigue^[n] w)≤B

theorem descenso (h : Pizarra B) : Visita B := by
  intro w p
  induction w using WellFounded.induction (measure punta).wf with
  | h w ih =>
    rcases lt_or_ge B (punta w) with l|l
    · obtain ⟨d,_,e⟩ := h w p l
      have u := (tachar p).mp e w p (fun _ _=>rfl)
      obtain ⟨j,f⟩ := ih _ u (mantiene p d).1
      exact ⟨j+d,by rw [Function.iterate_add_apply];exact f⟩
    exact ⟨0,l⟩

theorem tarde (h : Visita B) (p : viajero w) (n : ℕ) :
    ∃ j, n<j ∧ punta (sigue^[j] w)≤B := by
  obtain ⟨j,t⟩ := h _ (mantiene p (n+1)).1
  exact ⟨j+(n+1),by omega,by rw [Function.iterate_add_apply];exact t⟩

theorem equivalencia : Pizarra B ↔ Visita B := by
  refine ⟨descenso,fun h w p f=>?_⟩
  obtain ⟨d,l,t⟩ := tarde h p w
  have r : w<2^reloj w d := (l.trans_le (cotas p d).1).trans Nat.lt_two_pow_self
  have a := CodexBCongruenciaDeTramos.positiva w
  have s : CodexBDosRestosYUnaRuta.menor w d=w :=
    Nat.mod_eq_of_lt (r.trans_le (Nat.le_mul_of_pos_left _ a))
  exact ⟨d,by omega,by rw [Baja,s];exact t.trans_lt f⟩

theorem clases (h : Visita B) : Finitas := by
  refine ⟨B,fun x p=>?_⟩
  obtain ⟨q,e⟩ := destino p
  obtain ⟨j,t⟩ := h _ q
  obtain ⟨g,v⟩ := mantiene q j
  refine ⟨_,CodexBBajarUnaUve.positiva g,t,identicos_trans (identicos_trans e v) ?_⟩
  exact (CodexBIdentidad.shortcut _ _).mpr ⟨corte _,0,by rw [Salidas.iterar];rfl⟩

theorem excluye (h : Visita B) : SinFugas := by
  intro x p
  by_contra e
  have q := (destino p).1
  have j := (CodexBFugaEnLaRed.fuga p).mp (CodexBEntrada.fuga.mp e)
  have t : Function.Injective (fun i=>punta (sigue^[i] (proyecta x))) :=
    fun i k f=>j (CodexBResiduoDeLaUve.inyectiva (mantiene q i).1 (mantiene q k).1 f)
  obtain ⟨m,u⟩ := ((Set.finite_Iic B).preimage t.injOn).bddAbove
  obtain ⟨i,a,b⟩ := tarde h q m
  exact a.not_ge (u (show i∈(fun j=>punta (sigue^[j] (proyecta x))) ⁻¹' Set.Iic B from b))

theorem acotada (h : Acotada n) : ∃ B, Visita B := by
  obtain ⟨B,r⟩ := ((finita n).image punta).bddAbove
  refine ⟨B,fun w p=>?_⟩
  obtain ⟨i,t⟩ := CodexBInventarioDeCiclos.cola p (h _ p)
  exact ⟨i,r ⟨_,t,rfl⟩⟩

theorem criterio : (∃ B, Pizarra B) ↔ Finitas ∧ SinFugas := by
  constructor
  · rintro ⟨B,h⟩
    exact ⟨clases (descenso h),excluye (descenso h)⟩
  rintro ⟨f,g⟩
  obtain ⟨k,t⟩ := uniforme g f
  obtain ⟨B,h⟩ := acotada t
  exact ⟨B,equivalencia.mpr h⟩

theorem dos_vias : (∃ B, Pizarra B) ↔ ∃ b, CodexBReduccionPorVueltas.Memoria b :=
  criterio.trans CodexBReduccionPorVueltas.criterio.symm

end CodexBInduccionSinPeriodo
#print axioms CodexBInduccionSinPeriodo.descenso
#print axioms CodexBInduccionSinPeriodo.tarde
#print axioms CodexBInduccionSinPeriodo.equivalencia
#print axioms CodexBInduccionSinPeriodo.clases
#print axioms CodexBInduccionSinPeriodo.excluye
#print axioms CodexBInduccionSinPeriodo.criterio
#print axioms CodexBInduccionSinPeriodo.dos_vias
