import CodexBEscribirTodosLosBits

/- Codex B · R370. Las separaciones entre las marcas se prescriben libremente a partir del umbral. Cada calendario vive en una sola clase de índices de la subfamilia. -/
namespace CodexBUnCalendarioAMedida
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
open CodexBElMapaDeLosHuecos (Serie marcas tramo recuento)
open CodexBCopiaSimultanea (D alza cabecera)
open CodexBCincoFechasDeAjuste (cambia)
open CodexBEscribirTodosLosBits (Escribe solo_uno alguno)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s : ℕ → ℕ} {x y z i j k n p q r t a b c u v h g d N B m w : ℕ}
set_option maxHeartbeats 2150000

variable {f : ℕ → ℕ}

structure Plan (d : ℕ) (f : ℕ → ℕ) : Prop where
  inicial : f 0=d+1
  siguiente : ∀ k, 2*f k+3≤f (k+1)

noncomputable def trama (u v : ℕ) (f : ℕ → ℕ) (i : ℕ) :=
    if ∃ k, f k = i+1 then u else v

theorem crece (g : Plan d f) : StrictMono f :=
    strictMono_nat_of_lt_succ (fun k=>by have := g.siguiente k;omega)

theorem empieza (g : Plan d f) (k : ℕ) : d<f k := by
  have := (crece g).monotone (Nat.zero_le k)
  have := g.inicial
  omega

theorem pinta (_g : Plan d f) (e : Escribe x d (f (n+2)-d) (trama u v f))
    (l : d ≤ i) (w : i<f (n+2)) : bits x i=trama u v f i := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le l
  exact e t (by omega)

theorem marca (g : Plan d f) (e : Escribe x d (f (n+2)-d) (trama u v f))
    (l : k≤n+2) : bits x (f k-1)=u := by
  have r := empieza g k
  have t := (crece g).monotone l
  rw [pinta g e (by omega) (by omega),trama,ite_eq_left (by exact ⟨k,by omega⟩)]

theorem genera (g : Plan d f) (e : Escribe x d (f (n+2)-d) (trama u v f))
    (r : u≠v) : Serie (bits x) u v f n := by
  intro k l
  have t := empieza g k
  have y := (crece g).monotone (by omega : k+1≤n+2)
  refine ⟨r,by omega,g.siguiente k,marca g e (by omega),marca g e (by omega),?_⟩
  intro i a b
  rw [pinta g e (by omega) (by omega),trama,ite_eq_right]
  rintro ⟨z,w⟩
  rcases le_or_gt z k with h|h
  · have := (crece g).monotone h
    omega
  have : f (k+1)≤f z := (crece g).monotone h
  omega

theorem determina (g : Plan d f) (h : Serie (bits x) u v f n) :
    Escribe x d (f (n+2)-d) (trama u v f) := by
  intro i l
  have a : ∃ k, d+i<f k := ⟨n+2,by omega⟩
  let k := Nat.find a
  have t : d+i<f k := Nat.find_spec a
  have y : k≤n+2 := Nat.find_min' a (by omega)
  have m (z : ℕ) (p : z<k) : f z≤d+i := le_of_not_gt (Nat.find_min a p)
  have q : bits x (f k-1)=u := by
    rcases lt_or_eq_of_le y with b|b
    · exact (h k b).inicio
    rw [b]
    exact (h (n+1) (by omega)).final
  rw [trama]
  split
  · rename_i p
    obtain ⟨z,w⟩ := p
    have e : k=z := le_antisymm (Nat.find_min' a (by omega))
      ((crece g).le_iff_le.mp (by omega))
    rw [e,w] at q
    simpa only [Nat.add_sub_cancel] using q
  rename_i p
  have b : f k≠d+i+1 := fun e=>p ⟨k,e⟩
  have u₀ : 0<k := by
    by_contra! s
    rw [show k=0 by omega,g.inicial] at t b
    omega
  have v₀ := h (k-1) (by omega)
  apply v₀.fondo _ (m _ (by omega))
  rw [Nat.sub_add_cancel u₀];omega

theorem completa (g : Plan (D b) f) (a h n : ℕ) (r : u≠v) (p : u<2) (q : v<2) :
    ∃ z<2^(f (n+2)-D b), ∀ t,
      Serie (bits (alza a b h t)) u v f n ↔ t%2^(f (n+2)-D b)=z := by
  have c : ∀ i, trama u v f i<2 := by intro i;unfold trama;split <;> assumption
  obtain ⟨z,t,w⟩ := solo_uno c a b h (f (n+2)-D b)
  exact ⟨z,t,fun k=>(Iff.intro (determina g) (fun e=>genera g e r)).trans (w k)⟩

end CodexBUnCalendarioAMedida
#print axioms CodexBUnCalendarioAMedida.crece
#print axioms CodexBUnCalendarioAMedida.empieza
#print axioms CodexBUnCalendarioAMedida.pinta
#print axioms CodexBUnCalendarioAMedida.marca
#print axioms CodexBUnCalendarioAMedida.genera
#print axioms CodexBUnCalendarioAMedida.determina
#print axioms CodexBUnCalendarioAMedida.completa
