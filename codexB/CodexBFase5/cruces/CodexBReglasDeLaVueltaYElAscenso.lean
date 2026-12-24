import CodexBDosMandosParaElFrente

/- Codex B · R543. La primera salida divide por dos en los residuos del piso. La segunda aplica tres por x más uno y divide por dos en los residuos del siguiente. -/
namespace CodexBReglasDeLaVueltaYElAscenso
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


theorem formulas (p : x∈piso w) :
    (2*gira x=x+2*3^w ∨ 2*gira x=x+3*3^w) ∧
    (2*sube_piso x=3*x+1+2*3^(w+1) ∨ 2*sube_piso x=3*x+1+3*3^(w+1)) := by
  have s : 3^w%2=1 := by rw [Nat.pow_mod];norm_num
  unfold gira sube_piso boton escala
  rw [altura p,pow_succ]
  unfold T
  split_ifs <;> omega

theorem mismo (p : x∈piso w) : gira x∈piso w := by
  obtain ⟨a,b,_⟩ := forma p
  have s := (forma (piso_de (ambas (aparece p)).1)).2.2
  rw [sitio]
  rcases (formulas p).1 with e|e <;> exact ⟨by omega,by omega,s⟩

theorem arriba (p : x∈piso w) : sube_piso x∈piso (w+1) := by
  obtain ⟨a,b,_⟩ := forma p
  have s := (forma (piso_de (ambas (aparece p)).2)).2.2
  rw [sitio,pow_succ]
  rcases (formulas p).2 with e|e <;> rw [pow_succ] at e <;> exact ⟨by omega,by omega,s⟩

theorem divide (p : x∈piso w) : 2*gira x≡x [MOD 3^w] := by
  rcases (formulas p).1 with e|e <;> rw [e] <;> exact Nat.add_mul_mod_self_right _ _ _

theorem impar (p : x∈piso w) : 2*sube_piso x≡3*x+1 [MOD 3^(w+1)] := by
  rcases (formulas p).2 with e|e <;> rw [e] <;> exact Nat.add_mul_mod_self_right _ _ _

theorem unico (p : x∈piso w) (q : y∈piso w) (e : x≡y [MOD 3^w]) : x=y := by
  obtain ⟨a,b,_⟩ := forma p
  obtain ⟨c,d,_⟩ := forma q
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le a
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le c
  have f : u≡v [MOD 3^w] := by
    exact Nat.ModEq.add_left_cancel' _ e
  rw [f.eq_of_lt_of_lt (by omega) (by omega)]

end CodexBReglasDeLaVueltaYElAscenso
#print axioms CodexBReglasDeLaVueltaYElAscenso.formulas
#print axioms CodexBReglasDeLaVueltaYElAscenso.mismo
#print axioms CodexBReglasDeLaVueltaYElAscenso.arriba
#print axioms CodexBReglasDeLaVueltaYElAscenso.divide
#print axioms CodexBReglasDeLaVueltaYElAscenso.impar
#print axioms CodexBReglasDeLaVueltaYElAscenso.unico
