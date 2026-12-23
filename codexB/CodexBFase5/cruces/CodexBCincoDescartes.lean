import CodexBSeisSubfamilias
import CodexBMenorContraejemplo

/- Codex B · Excluir a cinco como mínimos gracias a una sola V final.
   Los seis continúan por encima de su propio inicio durante todos
   los pasos clásicos usados. -/
namespace CodexBCincoDescartes
open IgualdadIdentitaria CodexBUnionDeV CodexBBrazosAfines CodexBSeisSubfamilias
open CodexBMenorContraejemplo (Menor)
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
variable {x y t : ℕ}

def Descarta (x y : ℕ) :=
  0<y ∧ y<x ∧ Identicos x y ∧ ¬Raices.Minimo x ∧ ¬Menor x

theorem descarta (p : 0<y) (l : y<x) (e : Identicos x y) : Descarta x y := by
  refine ⟨p,l,e,fun m=>l.not_ge (m.2 y p e),?_⟩
  rintro ⟨_,g,b⟩
  exact l.not_ge (b _ p (fun f=>g ((mismo_destino e).mpr f)))

theorem padres : 94959∈QuinceMenos.pendientes ∧ 192511∈QuinceMenos.pendientes ∧
    180223∈QuinceMenos.pendientes ∧ 360447∈QuinceMenos.pendientes ∧
    378651∈QuinceMenos.pendientes ∧ 453871∈QuinceMenos.pendientes := by decide +kernel

theorem dos (t : ℕ) : Lazo A F Z 84 1 t :=
  verifica (a:=83) (b:=0) (by decide +kernel) (by decide +kernel) (by decide) t

theorem cancelacion (t : ℕ) :
    ∀ x ∈ [num B t,num C t,num D t,num E t,num F t], Descarta x (num A t) := by
  intro x p
  have e := CodexBListaDeV.junto (seis t) x (List.mem_cons_of_mem _ p)
    (num A t) (by simp)
  apply descarta _ _ e
  · rw [A,parametro]
    omega
  obtain ⟨a,b,c,d,f⟩ := orden t
  simp only [List.mem_cons,List.not_mem_nil,or_false] at p
  omega

def SinCaida (a : Linea) (n t : ℕ) :=
  ∀ i, 0 < i → i≤n → num a t<camino i (num a t)

theorem sin_caida (t : ℕ) : SinCaida A 84 t ∧ SinCaida B 54 t ∧ SinCaida C 56 t ∧
    SinCaida D 57 t ∧ SinCaida E 63 t ∧ SinCaida F 1 t := by
  unfold SinCaida
  exact ⟨crece (by decide +kernel) t,crece (by decide +kernel) t,
    crece (by decide +kernel) t,crece (by decide +kernel) t,crece (by decide +kernel) t,
    crece (by decide +kernel) t⟩

theorem remplazo (t y : ℕ) :
    (∀ x ∈ [num A t,num B t,num C t,num D t,num E t,num F t], Va x y) ↔
      Va (num A t) y ∧ Va (num F t) y :=
  ((seis t).2 y).symm.trans ((dos t).1.2 y)

end CodexBCincoDescartes
#print axioms CodexBCincoDescartes.padres
#print axioms CodexBCincoDescartes.dos
#print axioms CodexBCincoDescartes.cancelacion
#print axioms CodexBCincoDescartes.sin_caida
#print axioms CodexBCincoDescartes.remplazo
