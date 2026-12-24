import CodexBReglasDeLaVueltaYElAscenso

/- Codex B · R544. La salida horizontal recorre todo el piso de una sola vuelta. Para el piso k+1 el periodo mínimo de cada punto es dos por tres a la k. -/
namespace CodexBUnaSolaVueltaPorPiso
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


theorem en_piso (p : x∈piso w) (i : ℕ) : gira^[i] x∈piso w := by
  induction i with
  | zero => exact p
  | succ i ih => rw [Function.iterate_succ_apply'];exact mismo ih

theorem vueltas (p : x∈piso w) (i : ℕ) : 2^i*gira^[i] x≡x [MOD 3^w] := by
  induction i with
  | zero => simp [Nat.ModEq]
  | succ i ih =>
    rw [Function.iterate_succ_apply',pow_succ,mul_assoc]
    exact ((divide (en_piso p i)).mul_left _).trans ih

theorem punto (p : x∈piso w) (q : y∈piso w) (i : ℕ) :
    gira^[i] x=y ↔ 2^i*y≡x [MOD 3^w] := by
  constructor
  · rintro rfl
    exact vueltas p i
  intro e
  have h : Nat.Coprime (3^w) (2^i) :=
    ((show Nat.Coprime 3 2 by decide).pow_left w).pow_right i
  exact unico (en_piso p i) q
    (Nat.ModEq.cancel_left_of_coprime h.gcd_eq_one ((vueltas p i).trans e.symm))

theorem recorre (p : x∈piso (k+1)) (q : y∈piso (k+1)) :
    ∃ i<largo k, gira^[i] x=y := by
  obtain ⟨i,v,_,e⟩ := CodexBPasoTernario.ajusta (forma p).2.2 (forma q).2.2 0 (k+1)
  refine ⟨_,Nat.mod_lt i (by unfold largo;positivity),(punto p q _).mpr ?_⟩
  apply ((recorta i k).mul_right y).trans
  rw [e]
  exact Nat.add_mul_mod_self_left _ _ _

theorem cierra (p : x∈piso (k+1)) : gira^[largo k] x=x := by
  apply (punto p p _).mpr
  simpa only [one_mul] using (periodo k).mul_right x

theorem imagen (p : x∈piso (k+1)) :
    (range (largo k)).image (fun i=>gira^[i] x)=piso (k+1) := by
  ext y
  rw [mem_image]
  constructor
  · rintro ⟨i,_,rfl⟩
    exact en_piso p i
  intro t
  obtain ⟨i,l,v⟩ := recorre p t
  exact ⟨i,mem_range.mpr l,v⟩

theorem inyectiva (p : x∈piso (k+1)) :
    Set.InjOn (fun i=>gira^[i] x) (range (largo k)) := by
  apply card_image_iff.mp
  rw [imagen p,card_range,posiciones,largo]

theorem minima (p : x∈piso (k+1)) (a : 0 < i) (e : gira^[i] x=x) : largo k ≤ i := by
  by_contra! l
  have v : 0<largo k := by unfold largo;positivity
  exact a.ne' (inyectiva p (mem_range.mpr l) (mem_range.mpr v) e)

end CodexBUnaSolaVueltaPorPiso
#print axioms CodexBUnaSolaVueltaPorPiso.en_piso
#print axioms CodexBUnaSolaVueltaPorPiso.vueltas
#print axioms CodexBUnaSolaVueltaPorPiso.punto
#print axioms CodexBUnaSolaVueltaPorPiso.recorre
#print axioms CodexBUnaSolaVueltaPorPiso.cierra
#print axioms CodexBUnaSolaVueltaPorPiso.imagen
#print axioms CodexBUnaSolaVueltaPorPiso.inyectiva
#print axioms CodexBUnaSolaVueltaPorPiso.minima
