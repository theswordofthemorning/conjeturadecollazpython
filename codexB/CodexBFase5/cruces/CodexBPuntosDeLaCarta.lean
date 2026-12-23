import CodexBCartaEnUno

/- Codex B · Leer el grafo inducido sin introducir un identificador
   absoluto de cada vértice. Las fechas, las etiquetas y el orden
   determinan los recorridos locales, incluso si un sitio tiene
   varias descripciones en la carta. -/
namespace CodexBPuntosDeLaCarta
open CodexBCartaEntera (Nombre Lee carta compara representa visible)
open Salidas (iterar sumar T)
open Reinicios (alzar peso)
open CodexBVisita (paso)
attribute [local irreducible] T iterar peso
variable {D M x y z i j s t X Y Z : ℕ} {a : Nombre}
set_option maxHeartbeats 2200000

def Alcance (D x y : ℕ) := ∃ i≤D, ∃ j≤D, iterar j y = iterar i x
def Une (D M x X y Y : ℕ) := ∃ a, Lee D M x a y ∧ Lee D M X a Y

theorem vuelta (g : Une D M x X y Y) : Une D M X x Y y := by
  obtain ⟨a,p,q⟩ := g
  exact ⟨a,q,p⟩

theorem etiqueta (g : Une D M x X y Y) : y ≡ Y [MOD M] := by
  obtain ⟨a,p,q⟩ := g
  exact (show y ≡ Y [MOD 2^a.j*M] from p.resto.trans q.resto.symm).of_dvd (dvd_mul_left _ _)

theorem orden (h : carta D M x=carta D M X)
    (p : Une D M x X y Y) (q : Une D M x X z Z) : y≤z ↔ Y≤Z := by
  obtain ⟨_,e,f⟩ := p
  obtain ⟨_,g,j⟩ := q
  rw [←compara e g,h,compara f j]

theorem iguales (h : carta D M x=carta D M X)
    (p : Une D M x X y Y) (q : Une D M x X z Z) : y=z ↔ Y=Z := by
  rw [le_antisymm_iff,orden h p q,orden h q p,le_antisymm_iff]

theorem da (h : carta D M x=carta D M X) (p : Lee D M x a y) :
    ∃ Y, Lee D M X a Y := by
  have q := visible p
  rw [h] at q
  exact ⟨_,(Exists.choose_spec (Exists.choose_spec q)).1⟩

theorem asigna (h : carta D M x=carta D M X)
    (p : Lee D M x a y) (q : Une D M x X y Y) : Lee D M X a Y := by
  obtain ⟨Z,t⟩ := da h p
  rwa [(iguales h q (show Une D M x X y Z from ⟨_,p,t⟩)).mp rfl]

theorem punto (h : carta D M x=carta D M X) (f : Alcance D x y) :
    ∃ Y, Une D M x X y Y := by
  obtain ⟨i,p,j,q,t⟩ := f
  obtain ⟨_,a,_⟩ := representa p q t M
  obtain ⟨_,r⟩ := da h a
  exact ⟨_,_,a,r⟩

theorem centro (h : carta D M x=carta D M X) : Une D M x X x X := by
  obtain ⟨a,f,v,w⟩ := representa (Nat.zero_le D) (Nat.zero_le D)
    (show iterar 0 x = iterar 0 x by rfl) M
  obtain ⟨Y,b⟩ := da h f
  have t := b.cita
  rw [w,v,iterar,iterar] at t
  subst Y
  exact ⟨a,f,b⟩

theorem unica (r : y ≡ z [MOD 2^j]) (e : iterar j y = iterar j z) : y=z := by
  suffices ∀ a b, a≤b → a ≡ b [MOD 2^j] → iterar j a = iterar j b → a=b by
    rcases le_total y z with h|h
    · exact this _ _ h r e
    exact (this _ _ h r.symm e.symm).symm
  intro a b l v q
  obtain ⟨k,g⟩ := (Nat.modEq_iff_dvd' l).mp v
  rw [show b=a+2^j*k by omega,(alzar _ _ _).1] at q
  have n := Nat.le_mul_of_pos_left k (by positivity : 0<3^peso j a)
  have : k=0 := by omega
  subst k
  rw [mul_zero] at g
  omega

theorem bit (h : y ≡ Y [MOD 2^j*M]) (b : 2∣M) :
    T y ≡ T Y [MOD 2^j] ∧ y%2=Y%2 := by
  have l := h.of_dvd (Nat.mul_dvd_mul (dvd_refl (2^j)) b)
  have g := l.of_dvd (dvd_mul_left 2 (2^j))
  refine ⟨?_,g⟩
  suffices ∀ a b, a≤b → a ≡ b [MOD 2^j*2] → T a ≡ T b [MOD 2^j] by
    rcases le_total y Y with q|q
    · exact this _ _ q l
    exact (this _ _ q l.symm).symm
  intro a c u v
  obtain ⟨k,e⟩ := (Nat.modEq_iff_dvd' u).mp v
  rw [show 2^j*2*k=2^1*(2^j*k) by ring] at e
  have f := (alzar 1 a (2^j*k)).1
  rw [iterar,iterar,iterar,iterar,show a+2^1*(2^j*k)=c by omega,
    mul_left_comm] at f
  rw [f]
  unfold Nat.ModEq
  rw [Nat.add_mul_mod_self_left]

end CodexBPuntosDeLaCarta
#print axioms CodexBPuntosDeLaCarta.orden
#print axioms CodexBPuntosDeLaCarta.asigna
#print axioms CodexBPuntosDeLaCarta.punto
#print axioms CodexBPuntosDeLaCarta.centro
#print axioms CodexBPuntosDeLaCarta.bit
