import CodexBLasTresCopiasYElCambioDeBit

/- Codex B · R565. Sobre cada punto del mapa un prefijo binario arbitrario da la misma fórmula que un prefijo ternario. -/
namespace CodexBPonerCualquierPrefijoSobreElPlano
open Finset
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm identicos_refl LlegaA1 llega_a_1_iff Collatz)
open CodexBElMenorYLasDosCabeceras (llegada avanza paso_uno duplica)
open CodexBTodoViajeroTocaLaUltimaTerceraParte (cabecera punto frente pertenece en_frente contiene sube)
open CodexBElDestinoAltoRecuerdaAlBajo (nivel escala bajo escribe limite base)
open CodexBLosPisosDelFrenteTernario (piso tabla forma altura pertenece_tabla tamano)
open CodexBElFrenteAgotaLosPisos (sitio piso_de ubica_punto aparece)
open CodexBDosMandosParaElFrente (boton gira sube_piso paso_frente ambas)
open CodexBReglasDeLaVueltaYElAscenso (mismo arriba)
open CodexBCadaCandidataTieneOrigenUnico (centro normal pertenece_centro mismo_centro)
open CodexBElPrecioDeLaDireccionEnElFrente (precio fecha completa)
open CodexBLasTresCopiasYElCambioDeBit (copia triple seleccion)
open CodexBTrazo (Trazo junta)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def coloca (x p : ℕ) := p*escala x+x%escala x

theorem normaliza (q : x∈piso w) (p : ℕ) : coloca x p=p*3^w+x%3^w := by
  rw [coloca,escala,altura q]

theorem cero (p : ℕ) : coloca 2 p=p := by
  rw [normaliza (by simp [piso] : 2∈piso 0)]
  simp

theorem dos (q : x∈piso w) : coloca x 2=x := by
  rw [normaliza q]
  exact mismo_centro q

theorem uno (q : x∈piso w) : coloca x 1=bajo x := by
  have a := dos q
  unfold coloca bajo at *
  omega

theorem positivo (x : ℕ) (h : 0<p) : 0<coloca x p := by
  unfold coloca escala
  positivity

theorem lee (v : i<2^d) (p : ℕ) :
    Trazo d (peso d i) (2^d*p+i) (coloca (punto d i) p) := by
  have a := alzar d i p
  rw [add_comm i,add_comm (iterar d i),mul_comm (3^peso d i)] at a
  rw [normaliza (ubica_punto v),escribe,add_comm (2*3^peso d i),
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (limite v)]
  exact a

theorem pasa (q : x∈piso w) (v : b<2) (p : ℕ) :
    T (coloca x (2*p+b))=coloca (boton b x) p := by
  obtain ⟨i,h,rfl⟩ := en_frente.mp (aparece q)
  rw [←paso_frente h]
  have f : i+2^(6*w)*b<2^(6*w+1) := by
    rw [pow_succ]
    interval_cases b <;> omega
  rw [←(lee h (2*p+b)).1,←(lee f p).1,CodexBVisita.paso]
  congr 2
  ring

theorem tres (q : x∈piso (k+1)) (v : j<3) (p : ℕ) :
    coloca x (3*p+j)=coloca (copia (k+1) x j) p := by
  have a := dos q
  have t := (triple q v).1
  have l := dos t
  rw [normaliza q] at a
  rw [normaliza t,pow_succ 3 (k+1)] at l
  rw [normaliza q,normaliza t,pow_succ 3 (k+1)]
  unfold copia at *
  rw [add_mul,show 3*p*3^(k+1)=p*(3^(k+1)*3) by ring]
  interval_cases j <;> omega

end CodexBPonerCualquierPrefijoSobreElPlano
#print axioms CodexBPonerCualquierPrefijoSobreElPlano.normaliza
#print axioms CodexBPonerCualquierPrefijoSobreElPlano.cero
#print axioms CodexBPonerCualquierPrefijoSobreElPlano.dos
#print axioms CodexBPonerCualquierPrefijoSobreElPlano.uno
#print axioms CodexBPonerCualquierPrefijoSobreElPlano.positivo
#print axioms CodexBPonerCualquierPrefijoSobreElPlano.lee
#print axioms CodexBPonerCualquierPrefijoSobreElPlano.pasa
#print axioms CodexBPonerCualquierPrefijoSobreElPlano.tres
