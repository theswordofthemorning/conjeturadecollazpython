/- Suma de tres términos con una posible cancelación inicial.
   Con dos coincidencias tras la segunda discrepancia no hay cancelación. -/
import DosDiscrepancias
import PrecioDeCortes
namespace Camaleonas.Doble
open CadenaDeCortes
variable {w u v e : ℤ} {p q b c j : ℕ}

def terna (w u e : ℤ) (p q b : ℕ) : List Termino :=
  [⟨0,0,w⟩,⟨0,q+1+p,-u⟩,⟨b,q,e⟩]

theorem evaluar (w u e : ℤ) (p q b : ℕ) :
    suma (terna w u e p q b)=w-3^(q+1+p)*u+2^b*3^q*e := by
  simp [suma,valor,terna]
  ring

theorem sin_cancelacion (hv : Odd v) (he : e=8*v ∨ e=0)
    (hn : suma (terna w u e p q b)≠0)
    (hd : (2:ℤ)^(b+4) ∣ suma (terna w u e p q b)) :
    w-3^(q+1+p)*u≠0 := by
  intro hz
  rw [evaluar,hz,zero_add] at hd hn
  rcases he with rfl|rfl
  · obtain ⟨l,hl⟩ := hd
    rw [pow_add] at hl
    have hh : (2:ℤ)^b*(8*(3^q*v))=2^b*(16*l) := by
      linear_combination hl
    have hi := mul_left_cancel₀ (by positivity : (2:ℤ)^b≠0) hh
    have ht := ((by rw [Int.odd_iff]; decide : Odd (3:ℤ)).pow (n:=q)).mul hv
    rw [Int.odd_iff] at ht
    omega
  · simp at hn

theorem cadena (hw : Odd w) (hv : Odd v) (he : e=8*v ∨ e=0)
    (hc : 2≤c) (hn : suma (terna w u e p q b)≠0)
    (hd : (2:ℤ)^(b+2+c) ∣ suma (terna w u e p q b)) :
    Cadena (terna w u e p q b) (b+c) := by
  have aux (i : ℕ) (hi : i≤b+2+c) : (2:ℤ)^i ∣ suma (terna w u e p q b) :=
    dvd_trans (pow_dvd_pow 2 hi) hd
  have hz := sin_cancelacion hv he hn (aux _ (by omega))
  have hd' := aux b (by omega)
  rw [evaluar] at hd'
  have hd'' : (2:ℤ)^b ∣ w-3^(q+1+p)*u := by
    rw [mul_assoc] at hd'
    exact (dvd_add_left (dvd_mul_right _ _)).mp hd'
  have cero : Cadena [] 0 := by
    refine ⟨⟨by simp,by simp⟩,?_⟩
    intro xs z ys hh
    have := congrArg List.length hh
    simp at this
  have uno : Cadena [⟨0,0,w⟩] 0 := by
    apply anadir (z:=⟨0,0,w⟩) cero
    have h : w≠0 := by rw [Int.odd_iff] at hw; omega
    simp [Enlace,suma,valor,h]
  have dos : Cadena [⟨0,0,w⟩,⟨0,q+1+p,-u⟩] b := by
    apply anadir (z:=⟨0,q+1+p,-u⟩) uno
    refine ⟨by simp,fun _ => ?_⟩
    simpa [suma,valor,sub_eq_add_neg] using And.intro hz hd''
  exact anadir (z:=⟨b,q,e⟩) dos ⟨by simp,fun _ => ⟨hn,aux _ (by omega)⟩⟩

#print axioms sin_cancelacion
#print axioms cadena
end Camaleonas.Doble
