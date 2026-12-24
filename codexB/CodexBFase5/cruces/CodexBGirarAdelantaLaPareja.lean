import CodexBTresBloquesDobles

/- Codex B · R342. Recuperación de toda la repetición desde una rotación de un cuadrado interior. La primera pareja impide esa rotación. -/
namespace CodexBGirarAdelantaLaPareja
open CodexBPrimerasPosicionesDeUnTexto (Igual recorta)
open CodexBDosVentanasQueSeDesplazan (suma traslada)
open CodexBElRelojDeLasParidades (bits valor valoracion Distintos paridad)
open CodexBUnaSolaParejaAdelanta (Primera hasta par anticipa)
open CodexBUnBitDecideLaPareja (Coincide nueva)
open Salidas (iterar sumar T)
open Reinicios (peso alzar)
open CodexBLaDistanciaEntreCambios (intervalo)
open CodexBElSiguienteSegundoIndice (orden otra salto basico crece)
open CodexBTresBloquesDobles (Doble gira)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s : ℕ → ℕ} {x y z i j k m n p q r t a b u v h g : ℕ}
set_option maxHeartbeats 2150000

theorem llena {F : ℕ → Prop} (a : 0<p) (b : m+p≤k)
    (e : ∀ u, u+p<k → (F (u+p) ↔ F u))
    (g : ∀ u<p, F (m+u)) : ∀ v<k, F v := by
  induction m with
  | zero =>
    intro v l
    induction v using Nat.strong_induction_on with
    | h v ih =>
      by_cases u : v<p
      · simpa using g v u
      have w := ih (v-p) (by omega) (by omega)
      have c := (e (v-p) (by omega)).mpr w
      rwa [Nat.sub_add_cancel (by omega)] at c
  | succ m ih =>
    apply ih (by omega)
    intro u l
    cases u with
    | zero =>
      rw [add_zero]
      exact (e m (by omega)).mp (by
        rw [show m+p=m+1+(p-1) by omega]
        exact g (p-1) (by omega))
    | succ u =>
      rw [show m+(u+1)=m+1+u by omega]
      exact g _ (by omega)

def desde (s : ℕ → ℕ) (b : ℕ) := fun i=>s (b+i)

theorem prolonga (h : Igual s i j k) (l : i<j) (v : i≤b)
    (t : b+(j-i) ≤ i+k) (u : q<j-i)
    (g : ∀ r<j-i, desde s b r=desde s b (q+r)) :
    Igual s i (i+q) k := by
  apply llena (p:=j-i) (m:=b-i) (F:=fun z=>s (i+z)=s (i+q+z)) (by omega) (by omega)
  · intro a w
    have c := h a (by omega)
    have d := h (q+a) (by omega)
    rw [show i+(a+(j-i))=j+a by omega,←c,show i+q+(a+(j-i))=j+(q+a) by omega,
      ←d,add_assoc i q]
  intro z e
  unfold desde at g
  rw [show i+(b-i+z)=b+z by omega,show i+q+(b-i+z)=b+(q+z) by omega]
  exact g z e

theorem doble (h : Primera x k i j) (v : i≤b) (t : b+(j-i) ≤ i+k) :
    Doble (desde (bits x) b) (j-i) := by
  intro m u
  have g := (paridad.mpr h.2.2.1) (b-i+m) (by omega)
  unfold desde
  rw [show b+m = i+(b-i+m) by omega,show b+(j-i+m)=j+(b-i+m) by omega]
  exact g

theorem no_gira (h : Primera x k i j) (v : i≤b) (t : b+(j-i) ≤ i+k)
    (a : 0<q) (c : q<j-i) :
    ¬∀ r<j-i, desde (bits x) b r=desde (bits x) b (q+r) := by
  intro g
  exact h.2.2.2 i (i+q) (by omega) (by omega) (paridad.mp
    (prolonga (paridad.mpr h.2.2.1) h.1 v t c g))

end CodexBGirarAdelantaLaPareja
#print axioms CodexBGirarAdelantaLaPareja.llena
#print axioms CodexBGirarAdelantaLaPareja.prolonga
#print axioms CodexBGirarAdelantaLaPareja.doble
#print axioms CodexBGirarAdelantaLaPareja.no_gira
