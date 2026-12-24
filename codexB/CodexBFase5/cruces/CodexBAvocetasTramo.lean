import CodexBAvocetasPendiente

/- Codex B · R651 · Avocetas. En cualquier progresión hay tantos sufijos fijos consecutivos como se quiera con una misma llegada, un mismo peso y las mismas salidas para todos los prefijos. -/
namespace CodexBAvocetasTramo
open Salidas (iterar)
open Reinicios (peso)
open CodexBAvocetasPreguntas (numero)
open CodexBTodasLasClasesEnCadaLinea (linea)
open CodexBDosPrefijosEnCualquierProgresion (recorta)
open CodexBDosRelojesExactosYLaPosicionDeLaRacha (techo exactos)
open CodexBLaColaDePotenciasDeDos (PrimeraConPeso)
open CodexBAvocetasDosFases
open CodexBAvocetasPendiente
open CodexBPendientesImpares (Cita)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def Tramo (a m L w h j : ℕ) :=
  0<j ∧ ∀ i≤L, PrimeraConPeso w h (linea a m (j+i))

variable {a m L w h j i d p q : ℕ}

theorem ofrece (c : 0<m) (a L : ℕ) :
    ∃ W C, ∀ w≥W, ∀ h≥techo w C, ∃ j, Tramo a m L w h j := by
  obtain ⟨W,C,f⟩ := exactos (a+m*(L+1))
  refine ⟨W,C,fun w g h e=>?_⟩
  obtain ⟨x,_,s⟩ := f _ g _ e
  obtain ⟨j,u,_,v⟩ := recorta (d:=x+(a+m*(L+1))) (a:=a) (L:=L) (t:=x) c Nat.lt_two_pow_self
  refine ⟨j,u,fun i t=>?_⟩
  obtain ⟨k,n,b⟩ := v i t
  unfold linea
  rw [b]
  exact (s k n).1

theorem comun (g : Tramo a m L w h j) (v : i≤L) (p t : ℕ) :
    iterar (h+t) (numero a m (h+t) (j+i) p)=salida (t%2) (w+t/2) (m*p) :=
  fases (g.2 _ v) p t

theorem cabe (z : j+L≤d) : j+L<2^d := z.trans_lt Nat.lt_two_pow_self

theorem plazo (g : Tramo a m L w h j) (v : i≤L) (c : 0<m) (k : 0<p) (z : h≤d)
    (u : 53*q+95*h+53≤95*d+84*w) (s : 53*d+95*h+53≤95*d+84*w) :
    ¬Cita q (numero a m d (j+i) 0) (numero a m d (j+i) p) := by
  have l := g.2 i v
  simp only [descompone,mul_zero,Nat.add_zero]
  exact tarde l.1.1 (Nat.mul_pos c k) z (by rwa [l.2]) (by rwa [l.2])

theorem pared (c : 0<m) (a L : ℕ) :
    ∃ j C H, 0<j ∧ ∀ d≥H, j+L<2^d ∧ ∀ i≤L, ∀ p>0, ∀ q, 53*q+C≤95*d →
      ¬Cita q (numero a m d (j+i) 0) (numero a m d (j+i) p) := by
  obtain ⟨W,B,f⟩ := ofrece c a L
  let h := techo W B
  obtain ⟨j,g⟩ := f W le_rfl h le_rfl
  exact ⟨j,95*h+53,j+L+95*h+53,g.1,fun d z=>⟨cabe (by omega : j+L≤d),
    fun i v p k q u=>plazo g v c k (by omega) (by omega) (by omega)⟩⟩

end CodexBAvocetasTramo
#print axioms CodexBAvocetasTramo.ofrece
#print axioms CodexBAvocetasTramo.comun
#print axioms CodexBAvocetasTramo.cabe
#print axioms CodexBAvocetasTramo.plazo
#print axioms CodexBAvocetasTramo.pared
