import CodexBDobleMarca

/- Codex B · Dos enteros consecutivos se reúnen en 47 y alcanzan
   395 juntos. Tienen el mismo reloj y el mismo peso. Al levantarlos
   por igual, solo el segundo vuelve a salir por la cima prevista. -/
namespace CodexBPar395
open Salidas Reinicios CodexBRecordPrecio CodexBArbolCima CodexBPoda
open CodexBPodaRecord CodexBRecuperaV CodexBPiesPerdidos CodexBTraslado
open CodexBPrimerExceso CodexBCapasV
variable {t : ℕ}

def x (t : ℕ) := 257+2^28*t
def y (t : ℕ) := 258+2^28*t
def b (t : ℕ) := 394+3^18*t

theorem base : Llega 394 28 257 ∧ Llega 394 28 258 ∧
    peso 28 257=18 ∧ peso 28 258=18 ∧ Mayor 257 28 1 ∧
    (∀ i<28, Mayor 258 i 28) := by
  unfold Llega Mayor
  decide +kernel

theorem centrales : Falta 394 257 ∧ Conserva 394 258 := by
  obtain ⟨f,g,_,_,m,n⟩ := base
  exact ⟨⟨28,f,fun t=>m.not_ge (((record _ _).mp t) 1 (by decide)).le⟩,
    ⟨28,(entrada _ _ _).mpr ⟨g,(record _ _).mpr n⟩⟩⟩

theorem reunion (t : ℕ) :
    iterar 12 (x t)=47+3^6*(2^16*t) ∧ iterar 12 (y t)=47+3^6*(2^16*t) ∧
    iterar 28 (x t)=b t+1 ∧ iterar 28 (y t)=b t+1 ∧
    peso 28 (x t)=18 ∧ peso 28 (y t)=18 := by
  have d : iterar 12 257=47 ∧ iterar 12 258=47 ∧ peso 12 257=6 ∧ peso 12 258=6 := by
    decide +kernel
  have u : 2^28*t=2^12*(2^16*t) := by rw [←mul_assoc,←pow_add]
  obtain ⟨a,g,q,s,_⟩ := base
  unfold x y b
  refine ⟨by rw [u,(alzar _ _ _).1,d.1,d.2.2.1],by rw [u,(alzar _ _ _).1,d.2.1,d.2.2.2],
    by rw [(alzar _ _ _).1,q,a.1,add_right_comm],
    by rw [(alzar _ _ _).1,s,g.1,add_right_comm],
    (alzar _ _ _).2.trans q,(alzar _ _ _).2.trans s⟩

theorem izquierda (p : 0<t) :
    x t≤b t ∧ b t+1<T (x t) ∧ ¬Zona (b t) (x t) := by
  have h : T (x t)=386+3*2^27*t := by
    have q := (alzar 1 257 (2^27*t)).1
    rw [show iterar 1 257=386 by decide,show peso 1 257=1 by decide,←mul_assoc,←pow_add,pow_one,←mul_assoc] at q
    exact q
  have r : x t≤b t ∧ b t+1<T (x t) := by unfold b;rw [h];unfold x;norm_num;omega
  refine ⟨r.1,r.2,?_⟩
  intro w
  obtain ⟨i,e⟩ := hasta w
  rcases i with _|_|i
  · have : x t=b t+1 := e.1
    omega
  · have : T (x t)=b t+1 := e.1
    omega
  have q : T (x t)≤b t := e.2 1 (by omega)
  omega

theorem derecha (t : ℕ) : Llega (b t) 28 (y t) ∧ Conserva (b t) (y t) := by
  obtain ⟨_,g,_,s,_,n⟩ := base
  have q := criterio g (s.le) ((record _ _).mpr n) t
  rw [CodexBTraslado.paso,s,Nat.sub_self,pow_zero,mul_one] at q
  refine ⟨q,28,(entrada _ _ _).mpr ⟨q,(record _ _).mpr ?_⟩⟩
  intro i l
  have h := (CodexBPrecioPrefijo.prefijo 258 28 0 t).2 i l.le
  rw [pow_zero,mul_one] at h
  unfold Mayor y
  rw [h,(alzar _ _ _).2]
  exact n i l

end CodexBPar395

#print axioms CodexBPar395.centrales
#print axioms CodexBPar395.reunion
#print axioms CodexBPar395.izquierda
#print axioms CodexBPar395.derecha

