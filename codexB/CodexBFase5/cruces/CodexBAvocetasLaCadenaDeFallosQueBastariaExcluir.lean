import CodexBAvocetasElAmarreEnDosAlturasExactas

/- Codex B · R888 · Avocetas. Collatz falla exactamente si hay una cadena de paridades impares para la marca de 1. En ella ningún plazo reúne las cuatro ramas y se repiten bloques de instrucciones de cualquier longitud. -/
namespace CodexBAvocetasLaCadenaDeFallosQueBastariaExcluir
open Salidas (T iterar)
open CodexBAvocetasDiferencias (Fila nula_iff)
open CodexBAvocetasBorrarLasParejasDeIndices (lee)
open CodexBAvocetasCuatroListasParaTresNiveles (fila)
open CodexBAvocetasColumnas (Respeta)
open CodexBAvocetasLevantarUnaColumnaMixta (cuatro)
open CodexBAvocetasHastaElDobleDelNivel (Piso Fase)
open CodexBAvocetasTransportarHastaLosDosSiguientes (Dos)
open CodexBAvocetasDosNivelesRecuperanElAnterior (dos)
open CodexBAvocetasTresNivelesYTodoElIntervalo (todos)
open CodexBAvocetasPreguntas (marca si conserva)
open CodexBAvocetasCertificado (Juntas izq der)
open CodexBAvocetasDecision (acierta lectura encuentro)
open CodexBPendientesImpares (Cita)
open CodexBIdentidad (shortcut)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm identicos_refl LlegaA1 llega_a_1_iff Collatz)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {n x y D w q j k : ℕ} {f : Fila}

open CodexBAvocetasElTableroTernarioConRelojes (ramas nivel tablero lee_nivel paridad intervalo)
open Salidas (sumar)
variable {N r : ℕ}

open CodexBAvocetasUnaFechaParaUnaVentanaFinita (Resuelta clase marcas reloj parejas)

open CodexBAvocetasSeguirUnaExcepcionConcreta (Columna Falla)
open CodexBAvocetasLasDoscientasSesentaYDosOrdenes (Etiqueta Paso)
open CodexBAvocetasBloquesDeReglasQueVuelven (Cadena Vuelve escala juntos)
open CodexBAvocetasElAmarreEnDosAlturasExactas (criterio equivalencia)
variable {A : Columna}

theorem existe (h : ¬Collatz) : ∃ A, Falla (marca 1) A := by
  by_contra t
  have g (w : ℕ) (p : 0<w) : Fase (3^w) (marca 1) :=
    fun x v c=>Bool.eq_false_iff.mpr (fun e=>t ⟨(w,x),p,v,c,e⟩)
  apply h
  apply criterio.mpr
  intro H
  have v : 0<H+1 := by omega
  refine ⟨H+1,by omega,(equivalencia v).mpr ((marcas _).mp ((dos (conserva 1) v).mp ?_))⟩
  exact ⟨g _ (by omega),g _ (by omega)⟩

theorem excluye (u : Respeta f) (h : Falla f A) (q : ℕ) :
    acierta q (ramas (3^A.1) A.2)=false :=
  Bool.eq_false_iff.mpr (fun t=>Bool.false_ne_true ((paridad u t).symm.trans h.2.2.2))

theorem nunca (g : Collatz) (h : Falla (marca 1) A) : False := by
  have l : Piso (4*3^A.1) (marca 1) :=
    (marcas _).mpr (fun x v _=>g x (by omega))
  have t := CodexBAvocetasTresNivelesYTodoElIntervalo.basta l (dvd_pow_self _ h.1.ne')
  exact Bool.false_ne_true ((t _ h.2.1 h.2.2.1).symm.trans h.2.2.2)

theorem cadena : ¬Collatz ↔ ∃ C E, Cadena (marca 1) C E ∧
    (∀ n q, acierta q (ramas (3^(C n).1) (C n).2)=false) ∧
    (∀ n, (C 0).1+n≤(C n).1 ∧ (C n).1≤(C 0).1+2*n) ∧
    ∀ m, ∃ b, Vuelve E m b := by
  constructor
  · intro h
    obtain ⟨_,p⟩ := existe h
    obtain ⟨C,E,_,a,v⟩ := juntos (conserva 1) p
    exact ⟨C,E,a,fun n=>excluye (conserva 1) (a.1 n),escala a,v⟩
  rintro ⟨_,_,h,_⟩ g
  exact nunca g (h.1 0)

end CodexBAvocetasLaCadenaDeFallosQueBastariaExcluir
#print axioms CodexBAvocetasLaCadenaDeFallosQueBastariaExcluir.existe
#print axioms CodexBAvocetasLaCadenaDeFallosQueBastariaExcluir.excluye
#print axioms CodexBAvocetasLaCadenaDeFallosQueBastariaExcluir.nunca
#print axioms CodexBAvocetasLaCadenaDeFallosQueBastariaExcluir.cadena
