/- El caso −1 de la prueba de fuego para el factor 729. -/
import EscalaNucleo
import PruebaMersenne

namespace NucleoPositivo
open Salidas Copa PruebaM

theorem rastro : Fuego.Datos 38 729 1 18 := Fuego.datos (by decide +kernel)

theorem original {a i x u : Nat} (hx : x+1=2^a*u) (hi : i≤a) :
    iterar i x+1=3^i*(2^(a-i)*u) := by
  apply Fuego.datos (unos i)
  rw [← Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le hi,hx]

theorem escalado {a j x u : Nat} (hx : x+1=2^a*u) (hj : j≤a) (hg : 38≤j) :
    iterar j (729*x)+1=3^(j-14)*(2^(a-j)*u) := by
  have hr := Fuego.componer rastro (Fuego.datos (unos (j-38)))
  rw [show 38+(j-38)=j by omega] at hr
  have he : 729*x+729=2^j*(729*(2^(a-j)*u)) := by
    rw [Nat.mul_left_comm (2^j),← Nat.mul_assoc (2^j),← Nat.pow_add,Nat.add_sub_of_le hj,← hx]
    omega
  rw [hr _ _ he,← Nat.mul_assoc,show 729=3^6 by decide,← Nat.pow_add]
  rw [show 18+(j-38)+6=j-14 by omega]

theorem desplazar {a : Nat} (ha : 38≤a) :
    iterar 38 (729*M a)=iterar 24 (M (a-14)) := by
  have hm (b : Nat) : M b+1=2^b*1 := by
    rw [Nat.mul_one]
    exact Nat.sub_add_cancel (Nat.pow_pos (by decide))
  apply Nat.add_right_cancel (m:=1)
  rw [escalado (hm a) ha (by decide),original (hm (a-14)) (by omega : 24≤a-14)]
  rw [show a-14-24=a-38 by omega]

theorem separar_potencias {i j p q : Nat} (h : 3^i*2^p=3^j*2^q) : p=q := by
  have aux (a b c d : Nat) (he : 3^a*2^c=3^b*2^d) (hl : c<d) : False := by
    obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (show c+1≤d by omega)
    rw [Nat.pow_add,Nat.pow_succ, Nat.mul_right_comm (2^c),
        Nat.mul_comm (2^c), Nat.mul_assoc (2^e),← Nat.mul_assoc (3^b),Nat.mul_comm (2^c) 2,← Nat.mul_assoc] at he
    have ho : 3^a%2=1 := by rw [Nat.pow_mod]; simp
    have eq := Nat.eq_of_mul_eq_mul_right (show 0<2^c from Nat.pow_pos (by decide)) he
    omega
  exact Nat.le_antisymm (Nat.le_of_not_gt (fun hl => aux j i q p h.symm hl))
    (Nat.le_of_not_gt (fun hl => aux i j p q h hl))

theorem sin_cita {a x u i j : Nat} (hx : x+1=2^a*u) (hu : 0<u)
    (hi : i+38≤a) (hj : j+38≤a) :
    iterar i x≠iterar j (729*x) := by
  intro he
  have hl := congrArg (fun z => iterar 38 z+1) he
  simp only [← sumar] at hl
  rw [original hx hi,escalado hx hj (by omega),← Nat.mul_assoc,← Nat.mul_assoc] at hl
  have h := Nat.eq_of_mul_eq_mul_right hu hl
  have hij := separar_potencias h
  rw [← hij] at h
  have ht := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) h
  exact (Nat.ne_of_gt (Nat.pow_lt_pow_right (by decide : 1<3)
    (by omega : j+38-14<i+38))) ht


theorem sin_cita_doble {a x u i j : Nat} (hx : x+1=2^a*u) (hu : 0<u)
    (hi : i+38≤a) (hj : j+38≤a) (k : Nat) :
    iterar i (2^k*x)≠iterar j (729*(2^k*x)) := by
  intro h
  have he := congrArg (iterar k) h
  rw [← sumar,← sumar,Nat.add_comm i,Nat.add_comm j,sumar,sumar k j,
      Nat.mul_left_comm 729,dobles,dobles] at he
  exact sin_cita hx hu hi hj he

theorem barrera_fila (p b : Nat) (hp : 1≤p) :
    ∃ n, n%6=1 ∧ ∀ i j, i≤b → j≤b →
      iterar i (3^p*n+1)≠iterar j (729*(3^p*n+1)) := by
  let x := M (2*b+39)
  have hx : x+1=2^(2*b+39)*1 := by
    rw [Nat.mul_one]
    exact Nat.sub_add_cancel (Nat.pow_pos (by decide))
  have hu : x%3≠0 := by
    have hr := hx
    rw [Nat.mul_one] at hr
    have he : 2^(2*b+39)%3=2 := by
      rw [Nat.pow_add,Nat.pow_mul,Nat.mul_mod,Nat.pow_mod (2^2)]
      simp
    omega
  obtain ⟨k,n,_,hn,he⟩ := representante p x hp hu
  refine ⟨n,hn,?_⟩
  rw [← he]
  intro i j hi hj
  exact sin_cita_doble hx (by decide) (by omega) (by omega) k

def Prueba729 := ∀ a, 38≤a → a%2=1 → Junta (M a) (729*M a)

theorem mersenne : Mersenne ↔ Prueba729 := by
  constructor
  · intro h a ha _
    have h1 := h (a-14) (by omega)
    have h2 : Junta (729*M a) (M (a-14)) := ⟨38,24,desplazar ha⟩
    exact CotaRama.comun (h a (by omega)) ((mismo_fin h2).mpr h1)
  intro h a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro ha
    by_cases h0 : a<36
    · exact (salida a).mpr (inicial ha h0)
    by_cases he : a%2=0
    · have hg := impares_solo ((a-2)/2)
      rw [show 2*((a-2)/2)+1=a-1 by omega,show 2*((a-2)/2)+2=a by omega] at hg
      exact (mismo_fin hg).mp (ih _ (by omega) (by omega))
    by_cases h1 : a=37
    · rw [h1]
      exact ⟨340,by decide +kernel⟩
    have h2 : Junta (729*M a) (M (a-14)) := ⟨38,24,desplazar (by omega)⟩
    exact (mismo_fin (TresUnos.trans (h a (by omega) (by omega)) h2)).mpr
      (ih _ (by omega) (by omega))

#print axioms desplazar
#print axioms sin_cita_doble
#print axioms barrera_fila
#print axioms mersenne
end NucleoPositivo
