import CodexBAvocetasSoloFallosDelMismoResto

/- Codex B · R997 · Avocetas. Hay a lo sumo 18P cambios de unidades por cada columna rota del prefijo de módulo P. La clave es piso, número de duplicaciones y columna. -/
namespace CodexBAvocetasDieciochoPorElModulo
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasColumnas (Respeta)
open CodexBAvocetasUnaFilaConDosEscalas (h identidad seis)
open CodexBAvocetasUnaExcepcionFijaDePrueba (salida)
open CodexBAvocetasReducirTodoElPeriodo (doble)
open CodexBVentanaTernaria (largo periodo potencia recorta)
open CodexBAvocetasLosVerticesDelArbol (Vertices)
open CodexBAvocetasElPlazoDeLaProgresion (fuerza destino)
open CodexBAvocetasDosComparacionesFijas (pareja dos tablero dos_pisos)
open CodexBAvocetasUnTestEnUnSoloResto (prueba lee reduce)
open CodexBAvocetasPreguntas (marca conserva)
open CodexBAvocetasUnaFechaParaUnaVentanaFinita (clase)
open IgualdadIdentitaria (LlegaA1 Collatz)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {x y z a b c d e r i j k l m n B D w s t q P : ℕ} {f g : Fila}
open CodexBAvocetasLaUnidadEnElRestoElegido (Codigo factor existe valor)
open CodexBAvocetasHastaElDobleDelNivel (par)
open CodexBAvocetasUnaExcepcionConOtroTrito (impar)
open CodexBAvocetasUnIntervaloDesdeUnResiduo (bajo unidad representa intervalo)
open CodexBAvocetasElAmarreHastaVeinteVecesD (veinte)
open CodexBAvocetasUnTestEnUnSoloResto (pasa)
open CodexBAvocetasLasColumnasDeUnSoloResto (columna cabe)
open CodexBAvocetasCuantasColumnasTieneUnResto (orden coloca)
open CodexBAvocetasElPrecioDeCambiarUnBit (dos_potencias)
open CodexBAvocetasUnaVueltaEnLosRestosUno (ajenos ajeno)
open CodexBAvocetasLasComparacionesRotas (rotas rota)
open CodexBAvocetasElRastroDeUnFallo (Toca origen)
open Finset
open CodexBAvocetasDeUnCambioALaLista (cota sigue toca)
open CodexBAvocetasLaEscalaDeLaColumnaRota (Huella unica quita localiza)
open CodexBAvocetasSoloFallosDelMismoResto (lista malas miembro sitia)

theorem igual (u : Codigo a l x e r) (v : Codigo a l y e b)
    (g : Huella n z r) (h : Huella n z b) (q : x/3^(n+2)=y/3^(n+2)) :
    x=y := by
  have t := (unica g h).mul_left' 9
  rw [u.2.2.1,v.2.2.1,show 9*3^n=3^(n+2) by rw [pow_add,mul_comm];rfl] at t
  have c : x%3^(n+2)=y%3^(n+2) := (t.add_right_cancel' 1).cancel_left_of_coprime
    (dos_potencias _ _)
  have l := Nat.div_add_mod x (3^(n+2))
  rw [q,c,Nat.div_add_mod] at l
  exact l.symm

theorem cota_lista (u : Respeta f) (p : a%3≠0) (g : 0<l) (v : l≤n)
    (m : 2^(6*3^l)≤3^d) :
    (ajenos (3^(n+2)) f).card≤18*3^l*(malas f a l (n+d-l)).card := by
  classical
  have h : ∀ x∈ajenos (3^(n+2)) f,
      ∃ e r z, Codigo a l x e r ∧ z∈malas f a l (n+d-l) ∧ Huella n z r :=
    fun _ b=>sitia u p g v m b
  choose! E R Z b t r using h
  have j : (ajenos (3^(n+2)) f).card≤
      ((range 3) ×ˢ (range (6*3^l)) ×ˢ malas f a l (n+d-l)).card := by
    apply card_le_card_of_injOn (fun x=>(x/3^(n+2),E x,Z x))
    · intro x c
      exact mem_product.mpr ⟨mem_range.mpr
        ((Nat.div_lt_iff_lt_mul (by positivity)).mpr (ajeno.mp c).1),
        mem_product.mpr ⟨mem_range.mpr (b x c).1,t x c⟩⟩
    intro x c y q e
    obtain ⟨k,d,i⟩ := (show x/3^(n+2)=y/3^(n+2) ∧ E x=E y ∧ Z x=Z y by
      simpa only [Prod.mk.injEq] using e)
    exact igual (b x c) (by rw [d];exact b y q) (r x c)
      (by rw [i];exact r y q) k
  rw [card_product,card_product,card_range,card_range] at j
  exact j.trans_eq (by ring)

end CodexBAvocetasDieciochoPorElModulo
#print axioms CodexBAvocetasDieciochoPorElModulo.igual
#print axioms CodexBAvocetasDieciochoPorElModulo.cota_lista
