import Escala

/-!
  Prorrogar una clase física hasta una cita, conservando el signo
  que se le había asignado. Se da el paso de la progresión resultante.
-/
namespace TrasCorte
open Salidas SegundaVuelta Reinicios

variable {a b h s z n y t u e p d x : ℕ}

theorem despues (hz : z=0 ∨ z=1) (hs : s=0 ∨ s=1) (hy : y%3=z+1)
    (ho : a%2=1) (ha : a%3=0) (h : b<a)
    (h1 : 2^(previo z+d)*b < A z s*a) (h2 : A z s*a < 2^(previo z+d+1)*b)
    (n : ℕ) (hp : 4≤p) :
    ∃ i₀ : ℕ, ∀ i : ℕ,
    let t := i₀+2^(previo z+d+p+2)*i
    Signo (y+a*t) s ∧ Cita (n+b*t) (y+a*t) (previo z+d) p := by
  have hodd : (A z s*a)%2=1 := by
    unfold A
    rw [Nat.mul_mod,ho]
    norm_num [Nat.mul_mod,Nat.pow_mod]
  obtain ⟨i₀,q⟩ := fijar (C:=C z s) hodd (previo z+d) p y
    (base (A z s) (C z s) y n (previo z+d))
  refine ⟨i₀,?_⟩
  intro i
  let t := i₀+2^(previo z+d+p+2)*i
  obtain ⟨ht,x,v,he,hx,hv⟩ := q i
  obtain ⟨hny,hl,hr⟩ := franja h h1 h2 ht he
  have r : (y+a*t)%3=z+1 := by rw [Nat.add_mod,Nat.mul_mod,ha,zero_mul,Nat.zero_mod,
    add_zero,Nat.mod_mod,hy]
  obtain ⟨hs',hsit,hh⟩ := preparar hz hs r he hny hl
  exact ⟨hs',citar hp hh hsit hl hr hx hv⟩

/-- Un parámetro para cada prolongación y una misma escala para toda espera. -/
theorem todas (hz : z=0 ∨ z=1) (hs : s=0 ∨ s=1) (hy : y%3=z+1)
    (ho : a%2=1) (ha : a%3=0) (hb : 0<b) (h : b<a) (g : 3*b≤3^s*a) (n : ℕ) :
    ∃ d : ℕ, ∀ p : ℕ, 4≤p → ∃ i₀ : ℕ, ∀ i : ℕ,
    let t := i₀+2^(previo z+d+p+2)*i
    Signo (y+a*t) s ∧ Cita (n+b*t) (y+a*t) (previo z+d) p := by
  obtain ⟨d,h1,h2⟩ := ajuste hz hs ho hb g
  exact ⟨d,fun _ hp => despues hz hs hy ho ha h h1 h2 n hp⟩

/-- Resultado desde la clase de origen n+2^h u t, con u impar múltiplo de 3.
    El factor u permite mantener restricciones ternarias sobre el parámetro. -/
theorem desdeOrigen (hz : z=0 ∨ z=1) (hs : s=0 ∨ s=1)
    (hy : iterar h n%3=z+1) (hu : u%2=1) (ht : u%3=0)
    (hm : 2^h<3^peso h n) (hg : 3*2^h≤3^s*3^peso h n) :
    ∃ d : ℕ, ∀ p : ℕ, 4≤p → ∃ i₀ : ℕ, ∀ i : ℕ,
    let t := i₀+2^(previo z+d+p+2)*i
    let N := n+2^h*u*t
    Signo (iterar h N) s ∧ Cita N (iterar h N) (previo z+d) p ∧ Socio N := by
  have ho : (3^peso h n*u)%2=1 := by rw [Nat.mul_mod,hu];norm_num [Nat.pow_mod]
  have ha : (3^peso h n*u)%3=0 := by rw [Nat.mul_mod,ht,mul_zero,Nat.zero_mod]
  have e : 0<u := by omega
  have hb : 0<2^h*u := by positivity
  have h1 := Nat.mul_lt_mul_of_pos_right hm e
  have h2 := Nat.mul_le_mul_right u hg
  rw [mul_assoc,mul_assoc (3^s)] at h2
  obtain ⟨d,h3⟩ := todas hz hs hy ho ha hb h1 h2 n
  refine ⟨d,?_⟩
  intro p hp
  obtain ⟨i₀,c⟩ := h3 p hp
  refine ⟨i₀,?_⟩
  intro i
  let t := i₀+2^(previo z+d+p+2)*i
  have he : iterar h (n+2^h*u*t)=iterar h n+3^peso h n*u*t := by
    rw [mul_assoc,(alzar h n (u*t)).1,mul_assoc]
  obtain ⟨sg,hc⟩ := c i
  exact ⟨he.symm ▸ sg,he.symm ▸ hc,hc.desde h he⟩

#print axioms todas
#print axioms desdeOrigen
end TrasCorte
