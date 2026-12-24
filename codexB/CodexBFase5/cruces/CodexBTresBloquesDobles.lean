import CodexBElSiguienteSegundoIndice

/- Codex B · R341. Tres cuadrados de texto en el mismo punto. Si el tercero es demasiado corto el primero admite una rotación no trivial. -/
namespace CodexBTresBloquesDobles
open CodexBPrimerasPosicionesDeUnTexto (Igual recorta)
open CodexBDosVentanasQueSeDesplazan (suma traslada)
open CodexBElRelojDeLasParidades (bits valor valoracion Distintos paridad)
open CodexBUnaSolaParejaAdelanta (Primera hasta par anticipa)
open CodexBUnBitDecideLaPareja (Coincide nueva)
open Salidas (iterar sumar T)
open Reinicios (peso alzar)
open CodexBLaDistanciaEntreCambios (intervalo)
open CodexBElSiguienteSegundoIndice (orden otra salto basico crece)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s : ℕ → ℕ} {x y z i j k m n p q r t a b u v h g : ℕ}
set_option maxHeartbeats 2150000

def Doble (s : ℕ → ℕ) (p : ℕ) := ∀ i<p, s i=s (p+i)

theorem reduce (b : Doble s p) (c : Doble s q) (a : p<q)
    (l : i+(q-p)<p) : s i=s (i+(q-p)) := by
  have f := b (i+(q-p)) l
  rw [show p+(i+(q-p))=q+i by omega] at f
  exact (c i (by omega)).trans f.symm

theorem cierra (b : Doble s p) (c : Doble s q) (e : Doble s t)
    (w : p<q) (l : q<t) (u : t<p+q) (v : j<t-q) :
    s j=s (p-(t-q)+j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases a : j<q-p
    · have f := reduce c e l (i:=p-(t-q)+j) (by omega)
      rw [show p-(t-q)+j+(t-q)=p+j by omega,←b j (by omega)] at f
      exact f.symm
    have f := ih (j-(q-p)) (by omega) (by omega)
    have g := reduce b c w (i:=j-(q-p)) (by omega)
    have h := reduce b c w (i:=p-(t-q)+(j-(q-p))) (by omega)
    rw [show j-(q-p)+(q-p)=j by omega] at g
    rw [show p-(t-q)+(j-(q-p))+(q-p)=p-(t-q)+j by omega] at h
    exact g.symm.trans (f.trans h)

theorem gira (b : Doble s p) (c : Doble s q) (e : Doble s t)
    (w : p<q) (l : q<t) (u : t<p+q) :
    ∀ i<p, s i=s (t-q+i) := by
  intro i v
  by_cases a : i+(t-q)<p
  · rw [add_comm (t-q)]
    exact reduce c e l (by omega)
  let j := i+(t-q)-p
  have h := cierra b c e w l u (by unfold j;omega : j<t-q)
  rw [show p-(t-q)+j = i by unfold j;omega] at h
  rw [show t-q+i=p+j by unfold j;omega,←b j (by unfold j;omega)]
  exact h.symm

end CodexBTresBloquesDobles
#print axioms CodexBTresBloquesDobles.reduce
#print axioms CodexBTresBloquesDobles.cierra
#print axioms CodexBTresBloquesDobles.gira
