import CodexBOrdenDeTodoElGrupo

/- Codex B · Un solo parámetro para todos los viajeros del grupo.
   Cada posición conserva el padre y tiene su propio paso. -/
namespace CodexBDilatacionDeUnGrupo
open CodexBTextoDeUves CodexBAlturaDeUnGrupo CodexBPerfilDeUnGrupo
open CodexBFilasDeLectura (cadena tramo total)
open CodexBCambioDeBase (altura)
open CodexBParejasDelGrupo (Par sigue unico)
open CodexBOrdenDeTodoElGrupo (orden)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {z x y h k : ℕ} {L K : List Pieza}

def salto (h : ℕ) (L : List Pieza) :=
  589824*2^(28+14*largo L)*3^(altura (h+2)-total L)
def copia (h k z : ℕ) := z+D h*k
def posicion (h k x : ℕ) (L : List Pieza) := x+salto h L*k

theorem grande (h : ℕ) (L : List Pieza) : 0<salto h L := by unfold salto;positivity

theorem perfil (t : tope h z) (k : ℕ) : Mismo z (copia h k z) :=
  igual t (Nat.add_mul_mod_self_left _ _ _).symm

theorem balance (t : tope h z) (e : lee L x z) :
    3^total L*salto h L=2^(14*largo L)*D h := by
  have l := t _ _ (CodexBRutaAbierta.abre e)
  have a := CodexBCambioDeBase.ancho e
  have b : total L≤altura (h+2) := by unfold altura;omega
  rw [salto,D,pow_add]
  calc
    _ = 589824*(2^28*2^(14*largo L))*(3^total L*3^(altura (h+2)-total L)) := by ring
    _ = _ := by rw [←pow_add (3:ℕ),Nat.add_sub_of_le b];ring

theorem mueve (t : tope h z) (e : lee L x z) (k : ℕ) :
    lee L (posicion h k x L) (copia h k z) := by
  by_cases a : L=[]
  · subst L
    rw [lee] at e
    simp only [lee,e,posicion,salto,largo,total,mul_zero,add_zero,Nat.sub_zero,copia,D]
  obtain ⟨y,g⟩ := ((perfil t k).textos L).mp ⟨x,e⟩
  have b := (cadena a e).saldo e g
  simp only [CodexBBalanzaV.Balance,tramo,copia] at b
  have f : posicion h k x L=y := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^total L)
    rw [posicion,mul_add,←mul_assoc,balance t e,mul_assoc]
    rw [mul_add (2^_) z,add_comm (_*z),←add_assoc] at b
    exact Nat.add_right_cancel b
  rwa [f]

theorem pareja (t : tope h z) (e : lee L x z) (k : ℕ) :
    Par z (copia h k z) x (posicion h k x L) := ⟨L,e,mueve t e k⟩

theorem mas_lejos (t : tope h z) (e : Par z (copia h k z) x y) : x+k≤y := by
  obtain ⟨L,p,q⟩ := e
  have a := unico (pareja t p k) (show Par z (copia h k z) x y from ⟨L,p,q⟩)
  rw [←a,posicion]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (grande _ _)) _

theorem compara (t : tope h z) (p : lee L x z) (q : lee K y z) (k : ℕ) :
    x<y ↔ posicion h k x L<posicion h k y K :=
  orden (pareja t p k) (pareja t q k)

end CodexBDilatacionDeUnGrupo
#print axioms CodexBDilatacionDeUnGrupo.balance
#print axioms CodexBDilatacionDeUnGrupo.mueve
#print axioms CodexBDilatacionDeUnGrupo.pareja
#print axioms CodexBDilatacionDeUnGrupo.mas_lejos
#print axioms CodexBDilatacionDeUnGrupo.compara
