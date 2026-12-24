import CodexBAvocetasTramosEnUnaFibraTernaria

/- Codex B · R845 · Avocetas. Siempre que la última fila distinga dos clases, ambos bits reaparecen exponencialmente en cada altura grande. Dentro de una misma familia todas las lecturas proceden del mismo destino. -/
namespace CodexBAvocetasDosParidadesEnMuchosTramos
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

theorem origen (h : Invariantes G) (v : Distingue (G n)) (p : 0<m) (a L : ℕ) :
    ∃ C A B, ∀ d t, 4*t+C≤d → ∀ k, ∀ e, ∃ w, A+k≤w ∧ w≤A+k+B ∧
      ∃ y, y%3≠0 ∧ y<3^w ∧ lee n G (3^w*m) y=e ∧
        Tramos d L (t.choose k) (Salida a m d w y) := by
  obtain ⟨H,s,g⟩ := binomial p a L
  obtain ⟨B,b⟩ := ambas h v p
  refine ⟨H+4*(B+1),s+1,B,fun d t l k e=>?_⟩
  obtain ⟨w,q,u,y,c,r,z⟩ := b e (s+1+k) (by omega)
  refine ⟨w,q,u,y,c,r,z,?_⟩
  have eq : w=s+(w-(s+k))+k := by omega
  rw [eq] at r ⊢
  exact g d t _ k y (by omega) c r

theorem distintos (h : Invariantes G) (v : Distingue (G n)) (p : 0<m) (a L : ℕ) :
    ∃ C, ∀ d t, 4*t+C≤d → ∀ e, Tramos d L (t.choose (t/2))
      (fun i=>lee n (lectura a m G) (2^d) i=e) := by
  obtain ⟨C,_,_,f⟩ := origen h v p a L
  refine ⟨C,fun d t l e=>?_⟩
  obtain ⟨w,_,_,y,_,_,u,r⟩ := f d t l (t/2) e
  refine debilita r le_rfl (fun i b=>?_)
  rw [coloca,columnas h (show Trazo d w (a+m*i) y from b),u]

end CodexBAvocetasDosParidadesEnMuchosTramos
#print axioms CodexBAvocetasDosParidadesEnMuchosTramos.origen
#print axioms CodexBAvocetasDosParidadesEnMuchosTramos.distintos
