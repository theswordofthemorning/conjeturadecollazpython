import CodexBDosHuecosConLaMismaLongitud

/- Codex B · R368. Cada tres marcas consecutivas aportan dos cambios y dos franjas limpias. El recuento exacto sobre n tramos tiene una inversa por las fechas observadas. -/
namespace CodexBElMapaDeLosHuecos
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
open CodexBGirarAdelantaLaPareja (desde doble no_gira)
open CodexBFibonacciEnLasPrimerasParejas (Banda Escala tres dos)
open CodexBPrimerAnchoSinRepetidos (Separa)
open CodexBUnaSolaParejaAdelanta (existe)
open CodexBElInicioDeCadaCambio (Cambio aparece cambia exactamente comienzo)
open Finset Classical
open CodexBCuantasParejasTomaUnaSemilla (posicion cuadrado lista cambios)
open CodexBLongitudDeUnaCopia (por_fecha copia)
open CodexBDosBloquesDeParidad (criterio)
open CodexBLaUltimaAlarmaAparente (tope fin ultima limpio)
open CodexBCuantasParejasTomaUnaSemilla (primer)
open CodexBElInicioDeCadaCambio (unica)
open CodexBTresMarcasEnLaPalabra (Hueco Marcas cual central derecha)
open CodexBLosDosRelojesDeLasMarcas (Reloj exacto corto largo lectura)
open CodexBDosHuecosConLaMismaLongitud (mapa bandas dos_cambios)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s : ℕ → ℕ} {x y z i j k n p q r t a b c u v h g d N B m w : ℕ}
set_option maxHeartbeats 2150000

variable {f : ℕ → ℕ}

def Serie (s : ℕ → ℕ) (u v : ℕ) (f : ℕ → ℕ) (n : ℕ) :=
    ∀ k<n+2, Hueco s u v (f k) (f (k+1))

noncomputable def tramo (x b c : ℕ) :=
    (Ioc b c).filter (Cambio x)

theorem marcas (h : Serie s u v f n) (l : k<n) :
    Marcas s u v (f k) (f (k+1)) (f (k+2)) := by
  refine ⟨h k (by omega),h (k+1) (by omega),?_⟩
  intro i a b
  have g := h (k+2) (by omega)
  have := g.dist
  exact g.fondo i a (by omega)

theorem recuento (g : Marcas (bits x) u v a b c) :
    tramo x b c={b+1,c-b+a} := by
  have p := g.izq.pos
  have z := g.izq.dist
  have y := g.der.dist
  ext k
  simp only [tramo,mem_filter,mem_Ioc,mem_insert,mem_singleton]
  exact ⟨fun ⟨⟨l,w⟩,t⟩=>(dos_cambios g l w).mp t,
    fun e=>⟨⟨by omega,by omega⟩,(dos_cambios g (by omega) (by omega)).mpr e⟩⟩

theorem une (l : a≤b) (w : b≤c) (x : ℕ) :
    #(tramo x a c)=#(tramo x a b)+#(tramo x b c) := by
  have e : tramo x a c=tramo x a b ∪ tramo x b c := by
    ext k
    simp only [tramo,mem_union,mem_filter,mem_Ioc]
    grind
  have d : Disjoint (tramo x a b) (tramo x b c) := by
    rw [disjoint_left]
    intro k i j
    exact (mem_Ioc.mp (mem_filter.mp i).1).2.not_gt (mem_Ioc.mp (mem_filter.mp j).1).1
  rw [e,card_union_of_disjoint d]

theorem total (h : Serie (bits x) u v f n) :
    #(tramo x (f 1) (f (n+1)))=2*n := by
  induction n with
  | zero => simp [tramo]
  | succ n ih =>
    have g := marcas h (by omega : n<n+1)
    have r := g.izq.pos
    have t := g.izq.dist
    have e := g.der.dist
    have a : f 1≤f (n+1) := by
      have m : ∀ i≤n, f 1≤f (i+1) := by
        intro i w
        induction i with
        | zero => exact le_rfl
        | succ i ih =>
          have := (h (i+1) (by omega)).dist
          have := ih (by omega)
          omega
      exact m _ le_rfl
    have c := ih (fun k l=>h k (by omega))
    have y : f (n+1)+1≠f (n+2)-f (n+1)+f n := by omega
    rw [une a (by omega : f (n+1)≤f (n+2)),recuento g,c,card_pair y]
    omega

theorem inversa (g : Marcas (bits x) u v a b c)
    (e : Reloj x i (b+1) m) (d : Reloj x r (c-b+a) k) :
    b = i ∧ a=r ∧ c=m+i+2 ∧ c=k+r+1 ∧ k-m=b-a+1 := by
  have l := corto g.der
  have p := largo g
  have w := g.izq.dist
  have z := g.der.dist
  have s := unica e.1 l.1
  have t := unica d.1 p.1
  have b₀ := e.2.2
  have c₀ := d.2.2
  rw [s,l.2.2] at b₀
  rw [t,p.2.2] at c₀
  omega

end CodexBElMapaDeLosHuecos
#print axioms CodexBElMapaDeLosHuecos.marcas
#print axioms CodexBElMapaDeLosHuecos.recuento
#print axioms CodexBElMapaDeLosHuecos.une
#print axioms CodexBElMapaDeLosHuecos.total
#print axioms CodexBElMapaDeLosHuecos.inversa
