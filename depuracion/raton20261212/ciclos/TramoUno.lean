/- Comparación de cualquier longitud. Se cortan los tramos después
   de cada desacuerdo, incluso si éste es la última entrada. -/
import AlturaUno
namespace Camaleonas
open Salidas TresUnos Real

noncomputable def factorUno (h p : ℕ) : ℝ := max 1 (alfaGiro-1+(p:ℝ)/h)

structure LecturaUno (h n x s : ℕ) : Prop where
  ancho : 0<h
  positivo : 0<x
  distintas : iterar n x≠iterar h (iterar n x)
  exacto : desacuerdos n x (iterar h x)=s

variable {h n x s p : ℕ}

theorem factor_uno_inferior (h p : ℕ) : 1≤factorUno h p := le_max_left _ _

theorem factor_uno_superior (hh : 0<h) (hp : p≤h) : factorUno h p≤alfaGiro := by
  apply max_le (by linarith [banda_alfa.1])
  have ht : (p:ℝ)/h≤1 := (div_le_one (by positivity : (0:ℝ)<h)).mpr (by exact_mod_cast hp)
  linarith

theorem tramo_uno (hh : 0<h) (hx : 0<x) (hz : desacuerdos n x (iterar h x)=0) :
    alturaUno h (iterar (n+1) x) ≤ alturaUno h x+
      ((n:ℝ)+1)*(factorUno h (peso h x)-1) := by
  have paso (u : ℕ) (hu : 0<u) :
      alturaUno h (T u)-alturaUno h u≤factorUno h (peso h u)-1 := by
    have hd : alfaGiro-1+(peso h u:ℝ)/h≤factorUno h (peso h u) := le_max_right _ _
    linarith [cambio_uno hh hu]
  induction n with
  | zero =>
    simp only [iterar,Nat.cast_zero,zero_add,one_mul]
    linarith [paso x hx]
  | succ n ih =>
    have he := peso_trasladado h (n+1) x
    have hy : peso h (iterar (n+1) x)=peso h x := by unfold desacuerdos at hz; omega
    rw [desacuerdos_suma] at hz
    have hu := paso _ (PasoGiro.iterado_positivo hx (n+1))
    rw [hy] at hu
    rw [sumar (n+1) 1,show iterar 1 (iterar (n+1) x)=T (iterar (n+1) x) by rfl]
    push_cast
    linarith [ih (by omega)]

theorem LecturaUno.distinta (c : LecturaUno h n x s) : x≠iterar h x := by
  intro he
  apply c.distintas
  rw [←sumar,add_comm,sumar,←he]

theorem LecturaUno.sin_corte (c : LecturaUno h n x 0) : (n:ℝ)≤alturaUno h x := by
  have ht := (plazo_movil c.ancho c.positivo c.distinta c.exacto).trans (bandas_uno c.positivo h).1
  linarith

theorem LecturaUno.cortar (c : LecturaUno h n x (s+1)) :
    ∃ u, u≤n ∧ (u:ℝ)≤alturaUno h x ∧
      alturaUno h (iterar u x) ≤ factorUno h (peso h x)*alturaUno h x ∧
      (peso h (iterar u x)+1=peso h x ∨ peso h (iterar u x)=peso h x+1) ∧
      LecturaUno h (n-u) (iterar u x) s := by
  obtain ⟨i,hi,hz,he⟩ := elegir_primero (show 0<desacuerdos n x (iterar h x) by rw [c.exacto]; omega)
  have hl := (plazo_movil c.ancho c.positivo c.distinta hz).trans (bandas_uno c.positivo h).1
  have hv := mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr (factor_uno_inferior h (peso h x)))
  have hd := tramo_uno c.ancho c.positivo hz
  have hw := peso_trasladado h (i+1) x
  have ht := desacuerdos_suma (i+1) (n-(i+1)) x (iterar h x)
  rw [Nat.add_sub_of_le hi,c.exacto,he,←sumar,add_comm h (i+1),sumar (i+1) h] at ht
  unfold desacuerdos at he
  refine ⟨i+1,hi,by push_cast; exact hl,by linarith only [hv,hd],by omega,c.ancho,
    PasoGiro.iterado_positivo c.positivo _,?_,by omega⟩
  rw [←sumar,Nat.add_sub_of_le hi]
  exact c.distintas

#print axioms tramo_uno
#print axioms LecturaUno.cortar
end Camaleonas
