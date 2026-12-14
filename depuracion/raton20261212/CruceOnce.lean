/- Cambio de compañero por cruce de los dos lados de cada encuentro. -/
import SieteJuntos
namespace Transporte
open Salidas Copa Demora TresUnos SaltoTrece SieteRelojes Banda

def ConPlazo (x y H : Nat) :=
  ∃ i j, i≤H ∧ j≤H ∧ iterar i x=iterar j y

def Enlace (x u y v H : Nat) :=
  (ConPlazo x y H ∧ ConPlazo u v H) ∨ (ConPlazo x v H ∧ ConPlazo u y H)

def Transfiere (k r H : Nat) :=
  ∀ j, 1≤j → j≤7 → Enlace (fila k) (sitio k j) (fila r) (sitio r j) H

theorem junta {x y H : Nat} (h : ConPlazo x y H) : Junta x y := by
  obtain ⟨a,b,_,_,he⟩ := h
  exact ⟨a,b,he⟩

theorem equiv {x u y v H : Nat} (h : Enlace x u y v H) : Junta x u ↔ Junta y v := by
  rcases h with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact ⟨fun he => trans (vuelta (junta ha)) (trans he (junta hb)),
           fun he => trans (junta ha) (trans he (vuelta (junta hb)))⟩
  · exact ⟨fun he => trans (vuelta (junta hb)) (trans (vuelta he) (junta ha)),
           fun he => trans (junta ha) (trans (vuelta he) (vuelta (junta hb)))⟩

theorem criterio (plazo : Nat → Nat) : (∀ n, 0<n → Llega n) ↔
    ∀ k, 0<k → (∀ r, r<k → ¬Transfiere k r (plazo k)) → Acierto (fila k) := by
  constructor
  · exact fun h k _ _ => Ramas.once.mp h k
  intro h
  apply Ramas.once.mpr
  intro k
  change Acierto (fila k)
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk : k=0
    · subst k
      exact ⟨1,by decide,by decide,0,8,by decide⟩
    by_cases he : ∃ r, r<k ∧ Transfiere k r (plazo k)
    · obtain ⟨r,hr,ht⟩ := he
      obtain ⟨j,hl,hu,hg⟩ := ih r hr
      exact ⟨j,hl,hu,(equiv (ht j hl hu)).mpr hg⟩
    exact h k (by omega) (fun r hr ht => he ⟨r,hr,ht⟩)

def baseC := 61702035833798599934653109772957082872568481
def baseR := 1767004242845953112562498617037157764057
def zC := 85199933977212943282759039677263863279
def indice (t : Nat) := baseC+2^147*t
def companero (t : Nat) := baseR+2^59*(3^46*t)
def vecino (t : Nat) := zC+15*3^78*t

set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

theorem origenC : Tabla baseC 147 78 (zC+1) zC := by decide +kernel
theorem mitadC : Tabla (baseC/2) 146 78 zC zC := by decide +kernel
theorem nuevoC : Tabla baseR 59 32 zC (zC+1) := by decide +kernel

#print axioms criterio
#print axioms origenC
#print axioms mitadC
#print axioms nuevoC

theorem perfilC (t : Nat) :
    Perfil (indice t) 146 (vecino t+1) (vecino t) (vecino t) := by
  have h := perfil origenC mitadC t
  rw [show 3^78*(15*t)=15*3^78*t by omega, Nat.add_right_comm zC 1] at h
  exact h

theorem columnaC (t : Nat) :
    iterar 59 (fila (companero t))=vecino t ∧
    ∀ j, 1≤j → j≤7 → iterar 59 (sitio (companero t) j)=vecino t+1 := by
  have h (j : Nat) (hj : j≤7) := tabla_entera nuevoC (3^46*t) j hj
  have e : 3^32*(15*(3^46*t))=15*3^78*t := by omega
  constructor
  · rw [←cero]
    have ht := h 0 (by decide)
    rw [e,if_pos rfl] at ht
    exact ht
  intro j hl hu
  have ht := h j hu
  rw [e,if_neg (show j≠0 by omega),Nat.add_right_comm zC 1] at ht
  exact ht

theorem comunC (t j : Nat) (hl : 1≤j) (hu : j≤7) :
    iterar 88 (sitio (indice t) j)=fila (companero t) := by
  let v := 199370030456134334+2^59*t
  have h := (casoB v).2.2 j hl hu
  have hk : baseB+2^88*v=indice t := by unfold baseB v indice baseC; omega
  have hr : zB+15*3^46*v+1=fila (companero t) := by unfold zB v fila companero baseR; omega
  rw [hk,hr] at h
  exact h.1

theorem tamano (t : Nat) : companero t < indice t ∧
    34919*fila (companero t)<fila (indice t) ∧
    fila (indice t)<34920*fila (companero t) := by
  unfold fila companero indice baseC baseR
  omega

theorem cruzar (t : Nat) : Transfiere (indice t) (companero t) 147 := by
  intro j hl hu
  right
  exact ⟨⟨147,59,by decide,by decide,
    (perfilC t).1.trans ((columnaC t).2 j hl hu).symm⟩,
    ⟨88,0,by decide,by decide,comunC t j hl hu⟩⟩

#print axioms tamano
#print axioms cruzar

theorem desenlace {H M t : Nat} (hh : 150≤H) (hm : 2<M) (hl : Llega M)
    (hf : Final (H-148) (vecino t) M) :
    Vertical (indice t) H M ∧ Cruzada (indice t) H M ∧
    Vertical (companero t) (H-88) M := by
  obtain ⟨hx,hy,ht⟩ := perfilC t
  constructor
  · intro j hj hu
    rw [show H=147+(H-148)+1 by omega]
    exact consecutivos hm hl hf (.inr ⟨hx,(ht j hj hu).1⟩)
  constructor
  · intro j hj
    have he : iterar 146 (sitio (indice t/2) j)=vecino t := by
      by_cases h0 : j=0
      · rw [h0,cero]; exact hy
      exact (ht j (by omega) hj).2
    have hg := consecutivos (a:=147) (b:=146) (x:=fila (indice t)) (y:=sitio (indice t/2) j)
      hm hl hf (.inr ⟨hx,he⟩)
    rwa [show 147+(H-148)+1=H by omega, show 146+(H-148)+1=H-1 by omega] at hg
  intro j hj hu
  rw [show H-88=59+(H-148)+1 by omega]
  exact consecutivos hm hl hf (.inl ⟨(columnaC t).1,(columnaC t).2 j hj hu⟩)

theorem rescate (H A : Nat) (hh : 150≤H) :
    ∃ t M, A≤t ∧ 2<M ∧ Llega M ∧
      Vertical (indice t) H M ∧ Cruzada (indice t) H M ∧
      Vertical (companero t) (H-88) M ∧ Transfiere (indice t) (companero t) 147 ∧
      ¬Transfiere (indice t) (indice t/2) (H-1) := by
  obtain ⟨t,M,hv,hm,hl,hf⟩ := construir (H-148) zC 78 A (by omega) (by decide)
  obtain ⟨he,hc,hw⟩ := desenlace (t:=t) hh hm hl hf
  refine ⟨t,M,hv,hm,hl,he,hc,hw,cruzar t,?_⟩
  intro hu
  rcases hu 1 (by decide) (by decide) with ⟨⟨r,s,hr,_,ha⟩,_⟩|⟨⟨r,s,hr,_,ha⟩,_⟩
  · have h0 := (hc 0 (by decide)).2.2
    rw [cero] at h0
    have := (h0 r s ha).1
    omega
  have := ((hc 1 (by decide)).2.2 r s ha).1
  omega

#print axioms rescate
end Transporte
