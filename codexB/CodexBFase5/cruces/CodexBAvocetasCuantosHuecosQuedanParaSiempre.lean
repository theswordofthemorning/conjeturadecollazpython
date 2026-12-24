import CodexBAvocetasCantidadExponencialDeCadaParidad

/- Codex B · R854 · Avocetas. Si hubiera dos clases, al menos una constante por (33/25)^d tramos disjuntos del tablero de cuatro ramas quedarían sin reunión a cualquier plazo. -/
namespace CodexBAvocetasCuantosHuecosQuedanParaSiempre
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

open CodexBAvocetasCantidadExponencialDeCadaParidad (ambos lectura_fija)
open CodexBAvocetasDecision (acierta tablero exacto partida)
open CodexBAvocetasCobertura (todos_los_niveles)
open CodexBAvocetasContarLosTramosSinReunion (inicio vacios ninguno)
variable {q : ℕ}

theorem sin_amarre (u : bit {0,1,2,3} x a m d i=true) (q : ℕ) :
    acierta q (numero a m d i)=false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨_,l,f⟩ := (CodexBAvocetasDecision.lectura ..).mp h
  exact Bool.false_ne_true ((paridad (partida l f) x).symm.trans u)

theorem disjuntos (g : ¬Collatz) (p : 0<m) (a L : ℕ) :
    ∃ C K, ∀ d≥C, ∃ U : Finset ℕ, 33^d≤K*25^d*U.card ∧
      (∀ i∈U, ∀ j∈U, i≠j → i+L<j ∨ j+L < i) ∧ ∀ q, U⊆vacios a m L d q := by
  obtain ⟨C,K,f⟩ := ambos g (by decide : 0<1) p (by simp : Finset.Nonempty {0,1,2,3}) a L
  refine ⟨C,K,fun d e=>?_⟩
  obtain ⟨N,b,U,t,u,c⟩ := f d e true
  refine ⟨U,b.trans (Nat.mul_le_mul_left _ t),c,fun q i h=>(inicio ..).mpr ?_⟩
  obtain ⟨v,w,j⟩ := u i h
  exact ⟨v,w,fun k l=>sin_amarre (j k l) q⟩

theorem cota (g : ¬Collatz) (p : 0<m) (a L : ℕ) :
    ∃ C K, ∀ d≥C, ∀ q, 33^d≤K*25^d*(vacios a m L d q).card := by
  obtain ⟨C,K,f⟩ := disjuntos g p a L
  refine ⟨C,K,fun d l q=>?_⟩
  obtain ⟨_,t,_,u⟩ := f d l
  exact t.trans (Nat.mul_le_mul_left _ (card_le_card (u q)))

end CodexBAvocetasCuantosHuecosQuedanParaSiempre
#print axioms CodexBAvocetasCuantosHuecosQuedanParaSiempre.sin_amarre
#print axioms CodexBAvocetasCuantosHuecosQuedanParaSiempre.disjuntos
#print axioms CodexBAvocetasCuantosHuecosQuedanParaSiempre.cota
