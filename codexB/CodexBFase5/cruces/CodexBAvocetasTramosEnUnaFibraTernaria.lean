import CodexBAvocetasTramosDisjuntosDelTablero
import CodexBAvocetasFranjas

/- Codex B · R844 · Avocetas. Toda la franja reproduce los mismos relojes y el mismo peso hasta cada uno de los prefijos del destino. -/
namespace CodexBAvocetasTramosEnUnaFibraTernaria
open Finset
open Salidas (iterar T)
open Reinicios (peso)
open CodexBTrazo (Trazo junta)
open CodexBAvocetasCuentaDeUnaFibra
open CodexBAvocetasCuatroPorImpar (ceros unidad positivo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso grupo
variable {j t w v y k : ℕ}

open CodexBElMismoMargenParaBloquesEnteros (Lote acceso)
open CodexBUnaFranjaParaTodosLosPrefijos (cabe)
open CodexBDosPrefijosEnCualquierProgresion (recorta)
variable {a m L s H d i b c : ℕ}

open CodexBAvocetasUnaFranjaPorCadaAntecesor (Tramo distribuye separados)
variable {N M : ℕ} {P Q : ℕ → Prop}

open CodexBAvocetasTramosDisjuntosDelTablero (Tramos recoge debilita)
open CodexBAvocetasUnaEleccionPorCuatroPasos (pascal centro)
open CodexBAvocetasColumnas (Invariantes Distingue columnas)
open CodexBAvocetasEliminacion (Tabla lee)
open CodexBAvocetasFranjas (lectura coloca)
open CodexBAvocetasHuecosAcotadosEntreLosPesos (ambas)
variable {n W B r : ℕ} {G : Tabla} {e : Bool}

def Salida (a m d w y i : ℕ) := Trazo d w (a+m*i) y

theorem matriz (h : Salida a m d w y i) (p : ℕ) :
    Trazo d w (a+m*(2^d*p+i)) (3^w*m*p+y) := by
  rw [mul_assoc (3^w),show a+m*(2^d*p+i)=2^d*(m*p)+(a+m*i) by ring]
  exact CodexBUnaFranjaParaTodosLosPrefijos.levanta h _

theorem cantidad (p : 0<m) (a L : ℕ) :
    ∃ H s, ∀ j v y, y<3^(s+v) →
      Tramos (H+j) L (cuenta j v y) (Salida a m (H+j) (s+v) y) := by
  obtain ⟨H,s,g⟩ := distribuye p a L
  refine ⟨H,s,fun j v y h=>recoge (g j v y h) ?_⟩
  intro z u i b k l
  exact junta (b.2.2 k l) ((miembro ..).mp u)

theorem binomial (p : 0<m) (a L : ℕ) :
    ∃ H s, ∀ d t v k y, 4*t+4*v+H≤d → y%3≠0 → y<3^(s+v+k) →
      Tramos d L (t.choose k) (Salida a m d (s+v+k) y) := by
  obtain ⟨H,s,h⟩ := cantidad p a L
  refine ⟨H+18,s+1,fun d t v k y l u b=>?_⟩
  have z := pascal (t:=t) (v:=v) (j:=d-H) u (by omega) k
  rw [show s+1+v+k=s+(v+1+k) by omega] at b ⊢
  have q := h (d-H) _ _ b
  rw [Nat.add_sub_of_le (show H≤d by omega)] at q
  exact debilita q z (fun _ v=>v)

end CodexBAvocetasTramosEnUnaFibraTernaria
#print axioms CodexBAvocetasTramosEnUnaFibraTernaria.matriz
#print axioms CodexBAvocetasTramosEnUnaFibraTernaria.cantidad
#print axioms CodexBAvocetasTramosEnUnaFibraTernaria.binomial
