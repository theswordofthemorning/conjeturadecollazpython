import CodexBPrecioDelPeriodo

/- Codex B · R266. La cantidad de marcas que falta acotar
   puede elegirse para cada inicio o uniformemente. Se enlaza
   la condición con los circuitos y la red de 45. -/
namespace CodexBLaCotaQueFalta
open CodexBTodasLasUniones (Sitio)
open CodexBOchoFilas (U)
open CodexBPalabrasDeCincoLetras (mantiene tiempo avanza cotas)
open CodexBMismoViajeEnCincoLetras (misma)
open CodexBInduccionEnCincoLetras (Periodo positivo repite reconoce)
open CodexBLecturaEnUnaSolaCola (Hay periodo suficiente)
open CodexBPrecioDelPeriodo (siempre)
open CodexBNivelQueDetieneLosCircuitos (Corta misma_fuga)
open CodexBUnaResolucionParaTodos (Techo universal final cuarenta_y_cinco)
open CodexBReduccionPorVueltas (Memoria SinFugas)
open CodexBRepresentantesFinitos (Finitas)
open CodexBEntrada (Repite)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x q d B : ℕ}
set_option maxHeartbeats 1650000

def Comun (d : ℕ) := ∃ q, ∀ x, Sitio x → ∀ b, 0<b → Hay x b q d

theorem corta (h : ∀ x, Sitio x → Periodo x q) : Corta q := by
  intro w p g
  obtain ⟨m,r,l,v,t⟩ := h w p
  obtain ⟨i,j,f,s,b,e⟩ := CodexBSiElCircuitoSeRealiza.dos_alturas p g m
  exact e ((misma (mantiene p i) (mantiene p j)).mp
    (reconoce (repite t f) (repite t s) l (v.trans (Nat.le_succ _)) b))

theorem por_techo (h : Techo B) (p : Sitio x) : Periodo x (B+1) := by
  obtain ⟨m,t⟩ := h x (positivo p)
  have u (j : ℕ) : U^[m+j] x<B+1 := by
    rw [←avanza]
    exact Nat.lt_succ_of_le (t _ ((Nat.le_add_right m j).trans (cotas _ _).1))
  let f (i : Fin (B+1+1)) : Fin (B+1) := ⟨_,u i.val⟩
  obtain ⟨i,j,a,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have z : i.val≠j.val := fun v=>a (Fin.ext v)
  have g : U^[m+i.val] x=U^[m+j.val] x := congrArg Fin.val e
  rcases lt_or_gt_of_ne z with l|l
  · exact ⟨m+i.val,j.val-i.val,by omega,by omega,by
      rw [←Function.iterate_add_apply,show j.val-i.val+(m+i.val)=m+j.val by omega,g]⟩
  exact ⟨m+j.val,i.val-j.val,by omega,by omega,by
    rw [←Function.iterate_add_apply,show i.val-j.val+(m+j.val)=m+i.val by omega,g]⟩

theorem comun (l : 0<d) : Comun d ↔ ∃ b, Corta b := by
  constructor
  · rintro ⟨k,h⟩
    exact ⟨k,corta (fun w p=>(siempre p l).mp (h w p))⟩
  intro h
  obtain ⟨B,t⟩ := final.mp h
  exact ⟨B+1,fun _ p=>(siempre p l).mpr (por_techo t p)⟩

theorem finitas (l : 0<d) : Comun d ↔ Finitas ∧ SinFugas := (comun l).trans universal

theorem red (l : 0<d) : Comun d ↔ ∃ k, Memoria k := (comun l).trans cuarenta_y_cinco

theorem individual (p : Sitio x) (l : 0<d) :
    (∃ q, ∀ b, 0<b → Hay x b q d) ↔ Repite x := by
  constructor
  · rintro ⟨q,h⟩
    obtain ⟨i,k,a,_,e⟩ := (siempre p l).mp h
    by_contra g
    have t : i=k+i := misma_fuga.mp g (by change U^[i] x=U^[k+i] x;rw [Function.iterate_add_apply,e])
    omega
  intro r
  have h : ¬CodexBCircuitosSinLimiteDeLetras.Escapa x := fun g=>misma_fuga.mpr g r
  unfold CodexBCircuitosSinLimiteDeLetras.Escapa Function.Injective at h
  push Not at h
  obtain ⟨i,j,t,u⟩ := h
  have f : ∃ q, Periodo x q := by
    rcases lt_or_gt_of_ne u with a|a
    · exact ⟨j-i,i,j-i,by omega,le_rfl,by
        rw [←Function.iterate_add_apply,Nat.sub_add_cancel a.le];exact t.symm⟩
    exact ⟨i-j,j,i-j,by omega,le_rfl,by
      rw [←Function.iterate_add_apply,Nat.sub_add_cancel a.le];exact t⟩
  obtain ⟨q,g⟩ := f
  exact ⟨q,(siempre p l).mpr g⟩

end CodexBLaCotaQueFalta
#print axioms CodexBLaCotaQueFalta.corta
#print axioms CodexBLaCotaQueFalta.por_techo
#print axioms CodexBLaCotaQueFalta.comun
#print axioms CodexBLaCotaQueFalta.finitas
#print axioms CodexBLaCotaQueFalta.red
#print axioms CodexBLaCotaQueFalta.individual

