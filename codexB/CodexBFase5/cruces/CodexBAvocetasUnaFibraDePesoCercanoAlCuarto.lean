import CodexBAvocetasUnaExponencialConElPesoFijado

/- Codex B · R852 · Avocetas. Cuando el último prefijo distingue clases, cada paridad obliga a una fibra de peso a distancia acotada de d/4. Esa fibra ya contiene exponencialmente muchos tramos disjuntos. -/
namespace CodexBAvocetasUnaFibraDePesoCercanoAlCuarto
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

open CodexBAvocetasTramosEnUnaFibraTernaria (Salida binomial)

open CodexBAvocetasTramosEnUnaFibraTernaria (cantidad)
open CodexBAvocetasUnaExponencialConElPesoFijado (fijo)
variable {K : ℕ}

theorem fibra (h : Invariantes G) (v : Distingue (G n)) (p : 0<m) (a L : ℕ) :
    ∃ C A B, ∀ d t, C+4*t≤d → ∀ e, ∃ w, A+t≤w ∧ w≤A+t+B ∧
      ∃ y, y%3≠0 ∧ y<3^w ∧ lee n G (3^w*m) y=e ∧
        ∃ N, 33^(4*t)≤25^(4*t)*3*N ∧ Tramos d L N (Salida a m d w y) := by
  obtain ⟨H,s,g⟩ := cantidad p a L
  obtain ⟨B,b⟩ := ambas h v p
  refine ⟨H+4*(B+5)+58,s+5,B,fun d t l e=>?_⟩
  obtain ⟨w,q,u,y,c,r,z⟩ := b e (s+5+t) (by omega)
  refine ⟨w,q,u,y,c,r,z,?_⟩
  let x := w-(s+t)
  let f := d-(H+4*t)
  have eq : w=s+(x+t) := by unfold x;omega
  have a' : 5≤x := by unfold x;omega
  have b' : 4*x+58≤f := by unfold x f;omega
  refine ⟨_,fijo a' b' c t,?_⟩
  have j : d=H+(f+4*t) := by unfold f;omega
  rw [eq] at r
  have z' := g (f+4*t) _ _ r
  rwa [←eq,←j] at z'

theorem amplia (q : d≤4*t+B) (f : 33^(4*t)≤25^(4*t)*3*N)
    (l : 4*t≤d) : 33^d≤(33^B*3)*25^d*N := by
  calc
    _ ≤ 33^(4*t+B) := Nat.pow_le_pow_right (by decide) q
    _ = 33^B*33^(4*t) := by rw [pow_add,mul_comm]
    _ ≤ 33^B*(25^(4*t)*3*N) := Nat.mul_le_mul_left _ f
    _ = (33^B*3)*25^(4*t)*N := by ring
    _ ≤ _ := Nat.mul_le_mul_right N (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) l))

end CodexBAvocetasUnaFibraDePesoCercanoAlCuarto
#print axioms CodexBAvocetasUnaFibraDePesoCercanoAlCuarto.fibra
#print axioms CodexBAvocetasUnaFibraDePesoCercanoAlCuarto.amplia
