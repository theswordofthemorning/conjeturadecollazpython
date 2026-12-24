import CodexBUnaMarcaQueBajaAlDuplicar

/- Codex B · R584. Todo trito de la ruta inversa aumenta la marca a partir de la semilla dos. -/
namespace CodexBLosTresAumentosDeLaMarca
open Finset
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm identicos_refl LlegaA1 llega_a_1_iff Collatz)
open CodexBElMenorYLasDosCabeceras (llegada avanza paso_uno duplica)
open CodexBIdentidad (shortcut)
open CodexBLosTresLugaresDeUnaCandidata (DosRamas)
open CodexBElMargenQueSeMantieneAlDuplicar (Cerca)
open CodexBTodaEntradaAUnaEsUnaUveReal (genuina)
open CodexBUnaUveSinVecinosDeSuClaseEnNingunaEscala (Viva)
open CodexBElSaldoDeImparesAlLlegarAUno (altura valor saldo traza cruce)
open CodexBUnaMarcaQueBajaAlDuplicar (marca dos impar reloj duplica_marca)
open CodexBUnTritoEsUnCaminoReal (vert retorna recorre)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J W : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


theorem compara (s : 0<x) (t : 0<y) (u : 0<a) (l : a*x≤b*y)
    (v : 2^i*b^8≤2^j*a^8) :
    Nat.log 2 (x^8)+i≤Nat.log 2 (y^8)+j := by
  have h := Nat.pow_le_pow_left l 8
  rw [mul_pow,mul_pow] at h
  have f : 2^i*x^8≤2^j*y^8 := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<a^8)
    calc
      _ = 2^i*(a^8*x^8) := by ring
      _ ≤ 2^i*(b^8*y^8) := Nat.mul_le_mul_left _ h
      _ = 2^i*b^8*y^8 := by ring
      _ ≤ 2^j*a^8*y^8 := Nat.mul_le_mul_right _ v
      _ = _ := by ring
  have e := Nat.log_mono_right (b:=2) f
  rwa [reloj (by positivity : 0<x^8),reloj (by positivity : 0<y^8)] at e

theorem grande (v1 : 1<v) : 1<retorna v := by
  unfold retorna
  split_ifs <;> omega

theorem positivo (v1 : 1<v) : 0<vert v := by unfold vert;omega

theorem peso_real (v1 : 1<v) (v2 : LlegaA1 (vert v)) :
    LlegaA1 (vert (retorna v)) ∧
    altura (vert (retorna v))=altura (vert v)+2-((2^(v%3):ℕ):ℤ) := by
  have a := recorre (by omega : 0<v)
  have t := (avanza (vert (retorna v)) (2^(v%3))).mpr (by rw [a.1];exact v2)
  have h := traza t (2^(v%3))
  rw [saldo,a.1,a.2] at h
  exact ⟨t,by omega⟩

theorem aumenta (v1 : 1<v) (v2 : LlegaA1 (vert v)) :
    marca (vert v)+1≤marca (vert (retorna v)) := by
  have a := (peso_real v1 v2).2
  have t := positivo v1
  have u := positivo (grande v1)
  have r : v%3=0 ∨ v%3=1 ∨ v%3=2 := by omega
  unfold marca
  rcases r with r|r|r
  · have q : 1*vert v≤2*vert (retorna v) := by unfold vert retorna;rw [r];norm_num;omega
    have h := compara t u (by decide : 0<1) q (by decide : 2^0*2^8≤2^8*1^8)
    rw [r] at a
    norm_num at a
    omega
  · have q : 5*vert v≤4*vert (retorna v) := by unfold vert retorna;rw [r];norm_num;omega
    have h := compara t u (by decide : 0<5) q (by decide : 2^1*4^8≤2^0*5^8)
    rw [r] at a
    norm_num at a
    omega
  · have q : 26*vert v≤5*vert (retorna v) := by unfold vert retorna;rw [r];norm_num;omega
    have h := compara t u (by decide : 0<26) q (by decide : 2^19*5^8≤2^0*26^8)
    rw [r] at a
    norm_num at a
    omega

end CodexBLosTresAumentosDeLaMarca
#print axioms CodexBLosTresAumentosDeLaMarca.compara
#print axioms CodexBLosTresAumentosDeLaMarca.grande
#print axioms CodexBLosTresAumentosDeLaMarca.positivo
#print axioms CodexBLosTresAumentosDeLaMarca.peso_real
#print axioms CodexBLosTresAumentosDeLaMarca.aumenta
