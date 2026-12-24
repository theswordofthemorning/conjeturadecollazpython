import CodexBUnTritoPorPisoYUnBitFinal

/- Codex B · R551. El rectángulo de direcciones de k tritos y un bit cubre una vez cada punto del piso k+1. -/
namespace CodexBLaTablaCompletaDeDirecciones
open Finset
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBVisita (paso)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm identicos_refl LlegaA1 llega_a_1_iff Collatz)
open CodexBIdentidad (shortcut)
open CodexBElMenorYLasDosCabeceras (llegada avanza paso_uno duplica)
open CodexBAgregarUnCeroTrasElPrimerUno (Falla Marca Primera Paso)
open CodexBUnaSolaExcepcionEnElCorte (Cubierto)
open CodexBTodoViajeroTocaLaUltimaTerceraParte (cabecera punto frente pertenece en_frente extremo contiene crece sube cubre)
open CodexBElFrenteConservaCadaClase (representa cubierto)
open CodexBElDestinoAltoRecuerdaAlBajo (nivel escala bajo escribe limite nivel_punto base pareja comprime)
open CodexBLosPisosDelFrenteTernario (celda piso tabla posiciones ubica forma altura pertenece_tabla tamano)
open CodexBElFrenteAgotaLosPisos (sitio ubica_punto piso_de hasta aparece agota)
open CodexBDosMandosParaElFrente (boton gira sube_piso botones creacion ambas)
open CodexBReglasDeLaVueltaYElAscenso (formulas mismo arriba divide unico)
open CodexBVentanaTernaria (largo periodo recorta)
open CodexBUnaSolaVueltaPorPiso (en_piso vueltas recorre cierra)
open CodexBEncuentroDieciseis (viajero)
open CodexBLosTresLugaresDeUnaCandidata (DosRamas)
open CodexBTodasLasPrimerasUvesDeUnaSubfamilia (Uve)
open CodexBElPrecioDeUnCicloDesconocido (Periodico)
open CodexBCadaAscensoEsCandidatoAUve (resto candidata mod_nueve siguiente)
open CodexBCadaCandidataTieneOrigenUnico (centro normal pertenece_centro mismo_centro destino entrada)
open CodexBDosOCuatroPosicionesPorEntrada (ancho hijo desfase posicion arranca sigue nueve lee candidato)
open CodexBElOrigenDeCadaPosicion (ancla origen entra recupera unico_origen biyeccion)
open CodexBElPrecioDeLaDireccionEnElFrente (precio fecha cotas completa)
open CodexBUnTritoPorPisoYUnBitFinal (posicionT salto tipo tipo_bit unidad_bit legal paridad hijos)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def indice (k : ℕ) (a : ℕ × ℕ) := posicionT k a.1 a.2
def codigos (k : ℕ) := range (3^k) ×ˢ range 2

theorem trito (h : tipo n=tipo m) (l : salto n=salto m) : n%3=m%3 := by
  unfold tipo at h
  unfold salto at l
  split_ifs at * <;> omega

theorem corto (h : n<3^(k+1)) : n/3<3^k := by
  rw [pow_succ] at h
  exact (Nat.div_lt_iff_lt_mul (by decide)).mpr h

theorem unica (u : i<3^k) (v : j<3^k) (p : b<2) (q : c<2)
    (e : posicionT k i b=posicionT k j c) : i=j ∧ b=c := by
  have t := (CodexBUnTritoPorPisoYUnBitFinal.forma k i p).2
  have w := (CodexBUnTritoPorPisoYUnBitFinal.forma k j q).2
  have g : b=c := by rw [e] at t;omega
  refine ⟨?_,g⟩
  clear t w
  induction k generalizing i j b c with
  | zero => rw [pow_zero] at u v;omega
  | succ k ih =>
    rw [posicionT,posicionT] at e
    obtain ⟨t,m⟩ := biyeccion
      (CodexBUnTritoPorPisoYUnBitFinal.forma k (i/3) (tipo_bit i)).1 (hijos k i p)
      (CodexBUnTritoPorPisoYUnBitFinal.forma k (j/3) (tipo_bit j)).1 (hijos k j q) e
    have a := (CodexBUnTritoPorPisoYUnBitFinal.forma k (i/3) (tipo_bit i)).2
    have z := (CodexBUnTritoPorPisoYUnBitFinal.forma k (j/3) (tipo_bit j)).2
    rw [t] at a
    have f : tipo i=tipo j := by have := tipo_bit i;have := tipo_bit j;omega
    have h := trito f (by omega)
    have l := ih (corto u) (corto v) (tipo_bit i) (tipo_bit j) t f
    omega

theorem inyectiva (k : ℕ) : Set.InjOn (indice k) (codigos k) := by
  rintro ⟨i,b⟩ hi ⟨j,c⟩ hj e
  simp only [codigos,mem_coe,mem_product,mem_range] at hi hj
  exact Prod.ext (unica hi.1 hj.1 hi.2 hj.2 e).1 (unica hi.1 hj.1 hi.2 hj.2 e).2

theorem imagen (k : ℕ) : (codigos k).image (indice k)=piso (k+1) := by
  apply eq_of_subset_of_card_le
  · intro y t
    obtain ⟨⟨i,b⟩,h,rfl⟩ := mem_image.mp t
    have v := mem_range.mp (mem_product.mp h).2
    exact (CodexBUnTritoPorPisoYUnBitFinal.forma k i v).1
  rw [card_image_of_injOn (inyectiva k),posiciones,codigos,card_product,card_range,card_range,mul_comm]

end CodexBLaTablaCompletaDeDirecciones
#print axioms CodexBLaTablaCompletaDeDirecciones.trito
#print axioms CodexBLaTablaCompletaDeDirecciones.corto
#print axioms CodexBLaTablaCompletaDeDirecciones.unica
#print axioms CodexBLaTablaCompletaDeDirecciones.inyectiva
#print axioms CodexBLaTablaCompletaDeDirecciones.imagen
