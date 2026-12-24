import CodexBAvocetasUnaFibraDePesoCercanoAlCuarto

/- Codex B · R853 · Avocetas. La constante es independiente de la altura, el bit pedido y los relojes. Se conserva la información del peso de la fibra de origen. -/
namespace CodexBAvocetasCantidadExponencialDeCadaParidad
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

open CodexBAvocetasUnaFibraDePesoCercanoAlCuarto (fibra amplia)
open CodexBAvocetasParidad (elige estable extremo bit)
open CodexBAvocetasPreguntas (numero marca separa conserva)
open CodexBAvocetasParejas (Empareja paridad)
open IgualdadIdentitaria (Collatz)
variable {x : ℕ} {S : Finset ℕ}

theorem lectura_fija (g : ¬Collatz) (u : 0<x) (p : 0<m) (h : S.Nonempty) (a L : ℕ) :
    ∃ C A B, ∀ d t, C+4*t≤d → ∀ e, ∃ w, A+t≤w ∧ w≤A+t+B ∧
      ∃ y, y%3≠0 ∧ y<3^w ∧ (∀ i, Salida a m d w y i → bit S x a m d i=e) ∧
        ∃ N, 33^(4*t)≤25^(4*t)*3*N ∧ Tramos d L N (Salida a m d w y) := by
  have v := extremo (S.max'_mem h) (separa g u)
  obtain ⟨C,A,B,q⟩ := fibra (estable S (conserva x)) v p a L
  refine ⟨C,A,B,fun d t l e=>?_⟩
  obtain ⟨w,c,b,y,f,r,z,o⟩ := q d t l e
  refine ⟨w,c,b,y,f,r,fun i j=>?_,o⟩
  apply (CodexBAvocetasParidad.cuenta (S:=S) (n:=S.max' h) (fun j k=>S.le_max' j k) (marca x) a m d i).symm.trans
  rw [coloca,columnas (estable S (conserva x)) (show Trazo d w (a+m*i) y from j),z]

theorem ambos (g : ¬Collatz) (u : 0<x) (p : 0<m) (h : S.Nonempty) (a L : ℕ) :
    ∃ C K, ∀ d≥C, ∀ e, ∃ N, 33^d≤K*25^d*N ∧
      Tramos d L N (fun i=>bit S x a m d i=e) := by
  obtain ⟨C,_,_,q⟩ := lectura_fija g u p h a L
  refine ⟨C,33^(C+3)*3,fun d l e=>?_⟩
  obtain ⟨_,_,_,_,_,_,z,N,a,b⟩ := q d ((d-C)/4) (by omega) e
  exact ⟨N,amplia (by omega) a (by omega),debilita b le_rfl z⟩

end CodexBAvocetasCantidadExponencialDeCadaParidad
#print axioms CodexBAvocetasCantidadExponencialDeCadaParidad.lectura_fija
#print axioms CodexBAvocetasCantidadExponencialDeCadaParidad.ambos
