import CodexBTrasladarUnaCasilla
import CodexBAlturasCerradas

/- Codex B · Un lazo de peso cero tiene altura cero. Al variar el
   plazo y dejar el peso fijo se obtienen infinitas filas distintas
   de una sola órbita en cualquier subfamilia. -/
namespace CodexBFilasDiferentes
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBEncuentroDieciseis (viajero grande)
open CodexBCartografia
open CodexBIgualdadDeFilas (coincide mismaFila)
open CodexBAlcanzaCadaViajero (clase)
open CodexBCopiaSimultanea (D Q apto copia sincroniza dentro)
open IgualdadIdentitaria (Identicos)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {x y w a b h i j P : ℕ} {u v : Coordenadas}
set_option maxHeartbeats 1100000

theorem positivo (p : 0<x) (r : pista x x u) (t : u.2=0) : ¬0<u.1 := by
  intro q
  obtain ⟨s,d,l,g,e⟩ := CodexBAlturasCerradas.retorno r q
  have f : peso d (iterar s x)=0 := by rw [e] at t;simpa [marca] using t
  have a := (CodexBTrazo.nulo (d:=d) (x:= iterar s x) (y:= iterar s x)).mp ⟨g,f⟩
  have k : 1<2^d := Nat.one_lt_pow (by omega) (by decide)
  have m := Nat.mul_lt_mul_of_pos_right k (CodexBCopiasEnProgresion.positivo p s)
  rw [one_mul,←a] at m
  omega

theorem horizontal (p : 0<x) (r : pista x x u) (t : u.2=0) : u=0 := by
  have a := positivo p r t
  have f : pista x x (-u) := by obtain ⟨_,_,e⟩ := r;exact ⟨_,_,inversa e⟩
  have b := positivo p f (by simp [t])
  simp only [Prod.fst_neg] at b
  exact CodexBAlturasCerradas.neutra r (by omega)

theorem por_peso (p : 0<x) (g : pista x y u) (r : pista x y v) (e : u.2=v.2) : u=v := by
  obtain ⟨_,_,m⟩ := g
  obtain ⟨_,_,n⟩ := r
  exact sub_eq_zero.mp (by
    rw [sub_eq_add_neg]
    exact horizontal p ⟨_,_,triangula m (inversa n)⟩ (by simp [e]))

theorem separa (p : viajero w) (f : iterar i x=T w ∧ peso i x=P)
    (g : iterar j y=T w ∧ peso j y=P) : coincide x y ↔ i=j := by
  rw [CodexBTrasladarUnaCasilla.cambio p p f g rfl]
  constructor
  · intro s
    have e := horizontal (show 0<w by have := grande p;omega) s (by simp)
    have t := congrArg Prod.fst e
    simp only [Prod.fst_zero] at t
    omega
  rintro rfl
  simp only [sub_self]
  exact CodexBIgualdadDeFilas.cero.mpr ⟨0,rfl,rfl⟩

theorem mismaCola (e : iterar i x=T w) : Identicos x w :=
  (CodexBIdentidad.shortcut _ _).mpr ⟨i,1,by rw [e,iterar,iterar]⟩

theorem infinitas (s : viajero a) (b h : ℕ) (p : viajero w) :
    ∃ X : ℕ → ℕ, (∀ n, X n∈clase a b h ∧ viajero (X n) ∧ Identicos (X n) w) ∧
      ∀ n m, mismaFila (X n) (X m) ↔ n=m := by
  obtain ⟨L,_,d⟩ := CodexBCopiaSimultanea.umbral a b h 0
  have listo (n : ℕ) : apto a b h (L+n) :=
    ⟨d.1.trans (Nat.le_add_right _ _),d.2.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
  refine ⟨fun n=>copia a b h (L+n) w,fun n=>⟨(dentro s _ _ _ _).1,(dentro s _ _ _ _).2,
    mismaCola (sincroniza (listo n) p).1⟩,?_⟩
  intro n m
  exact (CodexBIgualdadDeFilas.exacta (dentro s _ _ _ _).2 (dentro s _ _ _ _).2).trans
    ((separa p (sincroniza (listo n) p) (sincroniza (listo m) p)).trans (by omega))

end CodexBFilasDiferentes
#print axioms CodexBFilasDiferentes.positivo
#print axioms CodexBFilasDiferentes.horizontal
#print axioms CodexBFilasDiferentes.por_peso
#print axioms CodexBFilasDiferentes.separa
#print axioms CodexBFilasDiferentes.mismaCola
#print axioms CodexBFilasDiferentes.infinitas
