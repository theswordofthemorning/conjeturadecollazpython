import CodexBUnImparEnFechaFija
import CodexBResiduoTrazo

/- Codex B · Un mismo plazo y un mismo peso para todos los viajeros.
   Cada subfamilia contiene una copia para cada plazo suficiente. -/
namespace CodexBCopiaSimultanea
open Salidas (T iterar sumar)
open Reinicios (alzar peso)
open CodexBEncuentroDieciseis (viajero en grande)
open CodexBAlcanzaCadaViajero (clase)
open CodexBVentanaTernaria (largo)
open CodexBUnImparEnFechaFija (Ajuste existe unica recorre)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {a b h w z y L N : ℕ}
set_option maxHeartbeats 1400000

def D (b : ℕ) := 16+b
def Q (a b h : ℕ) := peso (D b) a+(h+2)
def A (a b : ℕ) := iterar (D b) a
def apto (a b h L : ℕ) := largo (Q a b h)≤L ∧ A a b≤2^L
def tramo (a b h L w : ℕ) := Ajuste (Q a b h) (A a b) L (T w)
noncomputable def indice (a b h L w : ℕ) :=
  open Classical in if g : ∃ n, tramo a b h L w n then g.choose else 0
def alza (a b h n : ℕ) := a+589824*(2^b*3^h*n)
noncomputable def copia (a b h L w : ℕ) := alza a b h (indice a b h L w)

theorem impar (p : viajero w) :
    2*T w=3*w+1 ∧ T w%2=1 ∧ T w%3=2 ∧ 41≤T w := by
  have := CodexBNudoDeV.cuatro (en p)
  have := grande p
  rw [T,ite_eq_right (by omega)]
  omega

theorem umbral (a b h N : ℕ) : ∃ L≥N, apto a b h L := by
  let L := N+largo (Q a b h)+A a b
  have u : L<2^L := Nat.lt_pow_self (by decide)
  exact ⟨L,by unfold L;omega,by unfold L;omega,
    (show A a b≤L by unfold L;omega).trans u.le⟩

theorem reducido (r : a<589824*(2^b*3^h)) (l : largo (Q a b h)≤L) :
    apto a b h L := by
  have v : a<2^(D b)*3^(h+2) := by
    rw [show 2^(D b)*3^(h+2)=589824*(2^b*3^h) by unfold D;rw [pow_add,pow_add];ring];exact r
  have f : A a b<3^(Q a b h) := by
    unfold Q
    rw [pow_add]
    exact CodexBResiduoTrazo.tamano v
  have g : L<2^L := Nat.lt_pow_self (by decide)
  unfold largo at l
  exact ⟨l,by omega⟩

theorem ajusta (c : apto a b h L) (p : viajero w) :
    tramo a b h L w (indice a b h L w) := by
  have m := impar p
  have f : ∃ n, tramo a b h L w n := by
    apply existe (by omega : T w%3≠0)
    have u := Nat.mul_le_mul_left (2^L) m.2.2.2
    have l := c.1
    have i := Nat.pow_le_pow_right (n:=2) (by decide)
      (show largo (Q a b h)-1≤L by omega)
    have := c.2
    omega
  unfold indice
  rw [dite_eq_left f]
  exact f.choose_spec

theorem dentro (p : viajero a) (b h L w : ℕ) :
    copia a b h L w∈clase a b h ∧ viajero (copia a b h L w) := by
  refine ⟨⟨_,rfl⟩,?_⟩
  unfold copia alza viajero
  rw [Nat.add_mul_mod_self_left]
  exact p

theorem cabecera (a b h n : ℕ) :
    iterar (D b) (alza a b h n)=A a b+3^(Q a b h)*n ∧
    peso (D b) (alza a b h n)=peso (D b) a := by
  have g : alza a b h n=a+2^(D b)*(3^(h+2)*n) := by
    unfold alza D
    rw [pow_add,pow_add];ring
  rw [g,(alzar _ _ _).1,(alzar _ _ _).2]
  unfold Q A
  rw [←mul_assoc,←pow_add]
  exact ⟨rfl,rfl⟩

theorem sincroniza (c : apto a b h L) (p : viajero w) :
    iterar (D b+L) (copia a b h L w)=T w ∧
    peso (D b+L) (copia a b h L w)=peso (D b) a+1 := by
  obtain ⟨i,l,e⟩ := ajusta c p
  obtain ⟨f,g⟩ := recorre e (l.trans_le c.1)
  unfold copia
  rw [sumar,Cota.sumaPeso,(cabecera _ _ _ _).1,(cabecera _ _ _ _).2,f,g]
  exact ⟨rfl,rfl⟩

end CodexBCopiaSimultanea
#print axioms CodexBCopiaSimultanea.impar
#print axioms CodexBCopiaSimultanea.umbral
#print axioms CodexBCopiaSimultanea.reducido
#print axioms CodexBCopiaSimultanea.ajusta
#print axioms CodexBCopiaSimultanea.dentro
#print axioms CodexBCopiaSimultanea.cabecera
#print axioms CodexBCopiaSimultanea.sincroniza
