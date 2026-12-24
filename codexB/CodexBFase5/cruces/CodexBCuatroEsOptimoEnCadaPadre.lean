import CodexBCuatroAlarmasEnSietePasos

/- Codex B · R389. El máximo cuatro se alcanza en todo padre y en toda subfamilia prefijada. Se consigue en franjas de ancho fijo y comienzo arbitrariamente tardío. -/
namespace CodexBCuatroEsOptimoEnCadaPadre
open CodexBPrimerasPosicionesDeUnTexto (Igual recorta)
open CodexBDosVentanasQueSeDesplazan (suma traslada)
open CodexBElRelojDeLasParidades (bits valor valoracion Distintos paridad)
open CodexBUnaSolaParejaAdelanta (Primera hasta par anticipa)
open CodexBUnBitDecideLaPareja (Coincide nueva)
open Salidas (iterar sumar T)
open Reinicios (peso alzar)
open CodexBLaFaseDeLaCopia (copia Marca fase)
open CodexBCadaBloqueLeeUnaLetra (baja sube divide)
open CodexBAmpliarTodasLasPrimerasParejas (PrimeraEn texto multiplica exacta)
open CodexBPrimerAnchoSinRepetidos (Separa)
open CodexBUnaSolaParejaAdelanta (existe)
open CodexBElInicioDeCadaCambio (Cambio aparece cambia unica exactamente)
open CodexBElZoomHastaCualquierCorte (Dibuja escala viaje limpia cambios)
open CodexBEscribirTodosLosBits (alzada Escribe solo_uno)
open CodexBCopiaSimultanea (D alza)
open CodexBRamificacionDeUnaFecha (conserva)
open CodexBDosBloquesDeParidad (criterio)
open CodexBAmpliacionEnCadaSubfamilia (cabecera marca rama prefijo)
open CodexBCuatroEnUnaFranjaDeCambios (franja)
open CodexBDosCortesEnLaTiraDeCuatro (tira Vale binaria marcas traslado dentro antes)
open CodexBLasCuatroCopiasDeLaTira (primera segunda tercera cuarta)
open CodexBCuatroEstrenosACadaEscala (cuatro)
open Finset Classical
open CodexBElSiguienteSegundoIndice (otra)
open CodexBCuantasParejasTomaUnaSemilla (primer posicion)
open CodexBCuatroAlarmasEnSietePasos (Cuatro ancho cuatro_en)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s c w z : ℕ → ℕ} {a b d h i j k L m n p q r t u v x y H N A B I J K : ℕ}
set_option maxHeartbeats 3200000

def objetivos (n L : ℕ) : Finset ℕ :=
  {n*L, (n+2)*L, (n+4)*L, (n+6)*L}

noncomputable def lista (x n L : ℕ) :=
  (Ico (n*L) (n*L+7*L)).filter (Cambio x)

theorem cardinal (n : ℕ) (p : 0<L) : #(objetivos n L)=4 := by
  simp only [objetivos,add_mul]
  rw [card_insert_of_notMem (by simp only [mem_insert,mem_singleton];omega),
    card_insert_of_notMem (by simp only [mem_insert,mem_singleton];omega),
    card_insert_of_notMem (by simp only [mem_singleton];omega),card_singleton]

theorem valen (p : 0<L) (u : Cuatro x n L) (e : j∈objetivos n L) :
    j∈lista x n L ∧ iterar (primer x j) x≠iterar j x := by
  obtain ⟨a,b,c,d,y⟩ := u
  have h {i j : ℕ} (f : Primera x j i j) (l : n*L≤j) (r : j<n*L+7*L)
      (t : iterar i x≠iterar j x) :
      j∈lista x n L ∧ iterar (primer x j) x≠iterar j x :=
    ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨l,r⟩,cambia f⟩,
      by rw [←unica f (posicion (cambia f))];exact t⟩
  simp only [objetivos,mem_insert,mem_singleton] at e
  rcases e with rfl|rfl|rfl|rfl
  · exact h a le_rfl (by omega) (otra a d (by rw [add_mul];omega)).1
  · exact h b (by rw [add_mul];omega) (by rw [add_mul];omega)
      (otra b d (by simp only [add_mul];omega)).1
  · exact h c (by rw [add_mul];omega) (by rw [add_mul];omega)
      (otra c d (by simp only [add_mul];omega)).1
  exact h d (by rw [add_mul];omega) (by rw [add_mul];omega) y

theorem justo (g : Vale n) (p : 0<L) (u : Cuatro x n L) :
    lista x n L=objetivos n L ∧ #(lista x n L)=4 ∧
    ∀ j∈lista x n L, iterar (primer x j) x≠iterar j x := by
  have z : 5*(7*L)≤n*L := by rw [←mul_assoc];exact Nat.mul_le_mul_right L g.1
  have t : #(lista x n L)≤4 := by
    apply franja (x:=x) z
    intro i v
    obtain ⟨a,b⟩ := mem_filter.mp v
    exact ⟨b,mem_Ico.mp a⟩
  have e : objetivos n L=lista x n L :=
    eq_of_subset_of_card_le (fun _ v=>(valen p u v).1) (by rw [cardinal _ p];exact t)
  rw [←e]
  exact ⟨rfl,cardinal _ p,fun _ v=>(valen p u v).2⟩

theorem alcanza (g : Vale n) (l : 2*D b+4≤L) (a h : ℕ) :
    ∃ z<2^(2*ancho n L-D b), ∀ t, t%2^(2*ancho n L-D b)=z →
      Cuatro (alza a b h t) n L ∧ lista (alza a b h t) n L=objetivos n L ∧
      #(lista (alza a b h t) n L)=4 ∧
      ∀ j∈lista (alza a b h t) n L, iterar (primer (alza a b h t) j) (alza a b h t)≠
        iterar j (alza a b h t) := by
  have w : L≤ancho n L := Nat.le_mul_of_pos_left _ (by omega : 0<2*n+9)
  obtain ⟨z,p,q⟩ := rama l w a h (by decide : 1<2) (binaria n)
  refine ⟨z,p,fun t v=>?_⟩
  have e := cuatro_en g (marca l a (by decide : 1<2)) ((q t).mpr v)
  exact ⟨e,justo g (by omega) e⟩

theorem arbitrario (l : 2*D b+4≤L) (a h B : ℕ) :
    ∃ n, B≤n*L ∧ ∃ t, #(lista (alza a b h t) n L)=4 := by
  let n := 4*B+37
  have u : Vale n := by unfold Vale n;rw [Nat.mul_add_mod];constructor <;> omega
  obtain ⟨z,p,q⟩ := alcanza u l a h
  exact ⟨n,(show B≤n by unfold n;omega).trans (Nat.le_mul_of_pos_right _ (by omega)),
    z,(q z (Nat.mod_eq_of_lt p)).2.2.1⟩

end CodexBCuatroEsOptimoEnCadaPadre
#print axioms CodexBCuatroEsOptimoEnCadaPadre.cardinal
#print axioms CodexBCuatroEsOptimoEnCadaPadre.valen
#print axioms CodexBCuatroEsOptimoEnCadaPadre.justo
#print axioms CodexBCuatroEsOptimoEnCadaPadre.alcanza
#print axioms CodexBCuatroEsOptimoEnCadaPadre.arbitrario
