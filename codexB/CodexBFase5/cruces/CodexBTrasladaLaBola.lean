import CodexBEscalaDeLaBola
import CodexBSinRadioDeEncuentro

/- Codex B · Una traslación de toda la bola. Las fechas de la
   última capa se controlan también cuando el otro extremo no
   pertenece a una capa anterior. -/
namespace CodexBTrasladaLaBola
open Salidas (iterar)
open Reinicios (peso)
open CodexBEncuentroDieciseis (viajero)
open CodexBCartografia (Coordenadas Ruta marca anota enlace ventana tope)
open CodexBBolaDeLaCarta (Bola)
open CodexBEscalaDeLaBola (Escala vecino)
open CodexBOrdenDelMapa (paso)
open CodexBBiyectaCita (avanza centro)
open CodexBSinRadioDeEncuentro (acota razon)
open CodexBTrasladaCita (mueve)
attribute [local irreducible] Salidas.T iterar peso QuinceMenos.pendientes
variable {x a b y n R i j : ℕ} {u : Coordenadas} {d : ℕ → ℕ}
set_option maxHeartbeats 1800000

def mueveB (d : ℕ → ℕ) (n y : ℕ) := y+d y*(589824*n)
def borde (R x : ℕ) := 2^(45+(R*45+R*45))*x

theorem rango (p : Bola R x y) (q : i≤45) : iterar i y≤borde R x := by
  obtain ⟨k,t,_,r⟩ := p
  obtain ⟨s,l,m,h,g⟩ := tope r
  have b := (acota i y).2.trans (Nat.mul_le_mul_left _ (razon g.1))
  rw [←mul_assoc,←pow_add] at b
  exact b.trans (Nat.mul_le_mul_right x (Nat.pow_le_pow_right (by decide) (by omega)))

theorem marca_padre (d : ℕ → ℕ) (n y : ℕ) : y%589824=mueveB d n y%589824 := by
  rw [mueveB,mul_left_comm,Nat.add_mul_mod_self_left]

theorem mismo (d : ℕ → ℕ) (n y : ℕ) : viajero (mueveB d n y) ↔ viajero y := by
  unfold viajero
  rw [←marca_padre]

theorem orden (s : Escala R x d) (p : Bola R x a) (q : Bola R x b) (n : ℕ) :
    a≤b ↔ mueveB d n a≤mueveB d n b := by
  constructor
  · exact fun h=>Nat.add_le_add h (Nat.mul_le_mul_right _ (s.orden p q h))
  intro g
  by_contra! v
  exact g.not_gt (Nat.add_lt_add_of_lt_of_le v (Nat.mul_le_mul_right _ (s.orden q p v.le)))

theorem mide (s : Escala R x d) (f : i≤45) (n y : ℕ) :
    iterar i (mueveB d n y) ≡ iterar i y [MOD n] ∧ peso i (mueveB d n y)=peso i y := by
  obtain ⟨k,t⟩ := s.divide y
  rw [mueveB,t,mul_assoc,(centro f _ _).1,(centro f _ _).2]
  exact ⟨by unfold Nat.ModEq;rw [←mul_assoc k,←mul_assoc (2^_),←mul_assoc (3^_),
    Nat.add_mul_mod_self_right],rfl⟩

theorem viaje (s : Escala R x d) (p : Bola R x a) (q : Bola R x b)
    (h : viajero a) (l : viajero b) (t : i≤45) (f : j≤45)
    (e : iterar j b = iterar i a) (n : ℕ) :
    iterar j (mueveB d n b) = iterar i (mueveB d n a) := by
  obtain ⟨k,w⟩ := s.divide a
  have u : anota b j a i (marca b j-marca a i) := ⟨e,rfl⟩
  have g := vecino s p q u t f h l w
  rw [mueveB,mueveB,g,w,mul_assoc,mul_assoc (6^45)]
  exact (avanza f a i b (k*(589824*n))).1.trans
    (by rw [e,(centro t _ _).1])

theorem dos_sentidos (s : Escala R x d) (l : borde R x<n)
    (p : Bola R x a) (q : Bola R x b) (h : viajero a) (k : viajero b)
    (t : i≤45) (f : j≤45) :
    anota a i b j u ↔ anota (mueveB d n a) i (mueveB d n b) j u := by
  obtain ⟨A,G⟩ := mide s t n a
  obtain ⟨B,H⟩ := mide s f n b
  rw [anota,anota,marca,marca,marca,marca,G,H]
  refine and_congr_left fun _=>⟨fun e=>viaje s q p k h f t e n,fun e=>?_⟩
  rw [e] at A
  have c := A.symm.trans B
  unfold Nat.ModEq at c
  rwa [Nat.mod_eq_of_lt ((rango p t).trans_lt l),Nat.mod_eq_of_lt ((rango q f).trans_lt l)] at c

end CodexBTrasladaLaBola
#print axioms CodexBTrasladaLaBola.rango
#print axioms CodexBTrasladaLaBola.orden
#print axioms CodexBTrasladaLaBola.mide
#print axioms CodexBTrasladaLaBola.viaje
#print axioms CodexBTrasladaLaBola.dos_sentidos
