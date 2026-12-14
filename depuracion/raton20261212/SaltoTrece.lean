/- Comparación con salto trece y base 3n−1, sólo para n ≡ 3 (mod 4).
   Los relojes del salto no tienen cota ni condición de peso. -/
import InicioTernario

namespace SaltoTrece
open Salidas Copa TresUnos UnPasoMas

def Puentes : Prop :=
  ∀ n : Nat, n%4=3 → Junta (3*n-1) (3^14*n-1)

def Vecinos (n : Nat) := Junta (3*n-1) (9*n-1)

theorem vuelta {a b : Nat} (h : Junta a b) : Junta b a := by
  obtain ⟨i,j,e⟩ := h
  exact ⟨j,i,e.symm⟩

theorem pareja (w : Nat) (hw : w%4=3) : Junta (w-1) (3*w-1) := by
  refine ⟨2,2,?_⟩
  rw [iterar, paso (2*(w/4)+1) (by omega), iterar, paso (3*(w/4)+2) (by omega),
      iterar,iterar, paso (6*(w/4)+4) (by omega), iterar, paso (3*(w/4)+2) (by omega)]
  rfl

theorem puente185 (v : Nat) :
    iterar 8 (185+256*v-1) = iterar 8 (3*(185+256*v)-1) := by
  rw [show 185+256*v-1=184+2^8*v by omega,
      show 3*(185+256*v)-1=554+2^8*(3*v) by omega, trasladar,trasladar,
      show iterar 8 184=20 by decide, show iterar 8 554=20 by decide,
      show peso 8 184=3 by decide,show peso 8 554=2 by decide]
  omega

theorem puente237 (v : Nat) :
    iterar 9 (237+512*v-1) = iterar 9 (3*(237+512*v)-1) := by
  rw [show 237+512*v-1=236+2^9*v by omega,
      show 3*(237+512*v)-1=710+2^9*(3*v) by omega, trasladar,trasladar,
      show iterar 9 236=38 by decide, show iterar 9 710=38 by decide,
      show peso 9 236=4 by decide,show peso 9 710=3 by decide]
  omega

theorem avance (h : Puentes) (n : Nat) (hn : n%4=3) :
    Junta (3*n-1) (3*(3^14*n)-1) := by
  exact trans (h n hn) (pareja _ (by omega))

theorem regreso (h : Puentes) (n : Nat) (hn : n%4=3)
    (he : Vecinos (3^14*n)) : Vecinos n := by
  have h1 : Junta (9*n-1) (27*n-1) := by
    have := pareja (9*n) (by omega)
    rwa [show 3*(9*n)=27*n by omega] at this
  have h2 : Junta (27*n-1) (27*(3^14*n)-1) := by
    have := avance h (9*n) (by omega)
    rwa [show 3*(9*n)=27*n by omega,show 3*(3^14*(9*n))=27*(3^14*n) by omega] at this
  have h3 : Junta (9*(3^14*n)-1) (27*(3^14*n)-1) := by
    have := pareja (9*(3^14*n)) (by omega)
    rwa [show 3*(9*(3^14*n))=27*(3^14*n) by omega] at this
  exact trans (avance h n hn) (trans he (trans h3 (vuelta (trans h1 h2))))

def toca : Nat → Nat → Bool
  | 0, _ => false
  | k+1, w => w%256 == 185 || w == 237 || toca k ((377*w)%512)

set_option maxHeartbeats 3000000 in
theorem tabla : ∀ i : Fin 128, toca 64 (4*i.val+1) = true := by
  decide +kernel

theorem desplazar (h : Puentes) (k n : Nat) (hn : n%4=3)
    (hc : toca k (3*n%512) = true) : Vecinos n := by
  induction k generalizing n with
  | zero => simp [toca] at hc
  | succ k ih =>
    simp only [toca,Bool.or_eq_true, beq_iff_eq] at hc
    rcases hc with (h1|h1)|h2
    · have hh := puente185 ((3*n)/256)
      rw [show 185+256*(3*n/256)=3*n by omega,show 3*(3*n)=9*n by omega] at hh
      exact ⟨8,8,hh⟩
    · have hh := puente237 ((3*n)/512)
      rw [show 237+512*(3*n/512)=3*n by omega,show 3*(3*n)=9*n by omega] at hh
      exact ⟨9,9,hh⟩
    · apply regreso h n hn
      apply ih _ (by omega)
      rw [Nat.mul_mod_mod] at h2
      rw [show 3*(3^14*n)=377*(3*n)+512*(28023*n) by omega, Nat.add_mul_mod_self_left]
      exact h2

theorem impares (h : Puentes) (n : Nat) (hn : n%2=1) : Vecinos n := by
  rcases (show n%4=1 ∨ n%4=3 by omega) with h1|h1
  · have := pareja (3*n) (by omega)
    rw [show 3*(3*n)=9*n by omega] at this
    exact this
  · apply desplazar h 64 n h1
    have ht := tabla ⟨(3*n%512)/4,by omega⟩
    simp only at ht
    rwa [show 4*((3*n%512)/4)+1=3*n%512 by omega] at ht


theorem prolongar (h : Puentes) (k v : Nat) (hv : v%2=1) :
    Vecinos (2^k*v) := by
  induction k generalizing v with
  | zero => simpa using impares h v hv
  | succ k ih =>
    obtain ⟨i,j,he⟩ := ih (3*v) (by omega)
    refine ⟨i+1,j+1,?_⟩
    have hp := Nat.mul_pos (show 0<2^k from Nat.pow_pos (by decide)) (show 0<v by omega)
    rw [Nat.pow_succ',Nat.mul_assoc,iterar,iterar,
        paso (9*(2^k*v)-1) (by omega), paso (27*(2^k*v)-1) (by omega)]
    rw [Nat.mul_left_comm (2^k) 3, show 3*(3*(2^k*v))=9*(2^k*v) by omega,
        show 9*(3*(2^k*v))=27*(2^k*v) by omega] at he
    exact he

theorem descomponer (n : Nat) (hn : 0<n) : ∃ k v, n=2^k*v ∧ v%2=1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases (show n%2=1 ∨ n%2=0 by omega) with ho|he
    · exact ⟨0,n,by simp,ho⟩
    obtain ⟨k,v,hv,h⟩ := ih (n/2) (by omega) (by omega)
    refine ⟨k+1,v,?_,h⟩
    rw [Nat.pow_succ', Nat.mul_assoc,← hv]
    omega

theorem descenso (h : Puentes) (n : Nat) (hn : 0<n) :
    Junta (4*n-1) (2*n-1) := by
  obtain ⟨k,v,hv,h1⟩ := descomponer n hn
  have he := prolongar h k v h1
  rw [← hv] at he
  obtain ⟨i,j,h2⟩ := he
  refine ⟨j+2,i+1,?_⟩
  rw [iterar, paso (6*n-1) (by omega),iterar, paso (9*n-1) (by omega),
      iterar, paso (3*n-1) (by omega)]
  exact h2.symm

theorem equivalencia : (∀ n, 0<n → Llega n) ↔ Puentes := by
  constructor
  · intro h n hn
    obtain ⟨i,he⟩ := h (3*n-1) (by omega)
    obtain ⟨j,hf⟩ := h (3^14*n-1) (by omega)
    exact ⟨i,j,he.trans hf.symm⟩
  intro h n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h1 : n=1
    · exact ⟨0,h1⟩
    rcases (show n%2=0 ∨ n%4=1 ∨ n%4=3 by omega) with hh|hh|hh
    · rw [← un_paso n,paso (n/2) (by omega)]
      exact ih _ (by omega) (by omega)
    · rw [← avanza n 2,iterar,paso ((3*n+1)/2) (by omega),
          iterar,paso ((3*n+1)/4) (by omega),iterar]
      exact ih _ (by omega) (by omega)
    · have hr := descenso h (n/4+1) (by omega)
      rw [show 4*(n/4+1)-1=n by omega] at hr
      exact (mismo_fin hr).mpr (ih _ (by omega) (by omega))

#print axioms equivalencia

end SaltoTrece
