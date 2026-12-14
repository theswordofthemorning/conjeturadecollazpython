/- Subprogresiones que salen a tiempo exacto y separan los saltos de Y. -/
import SalidaCifras
namespace SalidaIndice
open FijoP Salidas TresUnos SieteRelojes

def Sale (r t c k : Nat) := ∃ n, n%2=1 ∧ z r t+c=2^k*n

def Ventana (r t c k : Nat) :=
  Sale r t c k ∧
  (∀ d, 1≤d → d≤7 →
    (if Elegido c d then
      (¬ Reune r t d (k+(distancia c-1))) ∧
      iterar (tiempo r+(k+pasos c)) (punto r t)=
        iterar (tiempo r+(k+pasos c)) (destino (punto r t) d)
    else ¬ Reune r t d (k+k/3))) ∧
  (c=3 → ¬ Reune r t 1 (k+(4*k-32)/11))

theorem resultado {r t k c n : Nat} (ht : t%2=1) (hc : c=3 ∨ c=5)
    (hk : 768≤k) (hr : k≤r) (hz : z r t+c=2^k*n) (hn : n%2=1)
    (hw : Residuo c k n) : Ventana r t c k := by
  refine ⟨⟨n,hn,hz⟩,?_,?_⟩
  · intro d hd hu
    split
    next he =>
      refine ⟨fun h => ?_,conectar hc hd hu (by omega) hz hw he⟩
      have hd' : 1≤distancia c ∧ distancia c≤153 := by unfold distancia; split <;> decide
      have hh := exigir ht hc hd hu (by omega)
        (by omega : k+(distancia c-1)≤815+2*r+2) hz h
      rw [if_pos he] at hh
      omega
    next he => exact solos ht hc hd hu hk hr hz he
  rintro rfl
  exact primero ht hk hr hz

theorem dentro {r t k c : Nat} (ht : t%2=1) (hc : c=3 ∨ c=5)
    (hk : 768≤k) (hr : k≤r) (hz : z r t%2^k=2^k-c) :
    ∃ v, v<2^(pasos c) ∧ ∀ j, Ventana (r+2^(k-2)*(v+2^(pasos c)*j)) t c k := by
  obtain ⟨p,hp,ho,hw⟩ := elegir hc k
  have hs : 1≤pasos c ∧ pasos c≤256 := by unfold pasos; split <;> decide
  have h8 : 8≤2^k := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 3≤k)
  obtain ⟨v,hv,hh⟩ := elevar ht (by omega) (by omega) (by omega) (by omega) hz hp ho
  refine ⟨v,hv,fun j => ?_⟩
  obtain ⟨u,hu⟩ := hh j
  have hm : 2 ∣ 2^(pasos c) := Nat.pow_dvd_pow 2 hs.1
  have he : (p+2^(pasos c)*u)%2=1 := by
    obtain ⟨m,he⟩ := hm
    rw [he,Nat.mul_assoc,Nat.add_mul_mod_self_left,ho]
  exact resultado ht hc hk (by omega) hu he (hw u)

#print axioms dentro


def fase (t : Nat) := if t%8<4 then 3 else 5

theorem fase_ok (t : Nat) : fase t=3 ∨ fase t=5 := by
  unfold fase
  split <;> simp

theorem bajos : ∀ a : Fin 8, a.val%2=1 →
    let c := if a.val<4 then 3 else 5
    (1*(5*a.val))%8=8-c ∨ (3*(5*a.val))%8=8-c := by decide

theorem paridad {t : Nat} (ht : t%2=1) (k : Nat) :
    ∃ a, k≤a ∧ a≤k+1 ∧ z a t%8=8-fase t := by
  have he := bajos ⟨t%8,by omega⟩ (by dsimp only; omega)
  dsimp only at he
  have hh (r : Nat) : z r t%8=(3^(453+r)%8*(5*(t%8)))%8 := by
    rw [ocho,←Nat.mul_mod_mod (3^(453+r)%8),Nat.mul_mod_mod 5 t, Nat.mul_mod_mod,Nat.mod_mul_mod]
  unfold fase
  let m := (453+k)/2
  rcases (show 453+k=2*m ∨ 453+k=2*m+1 by unfold m; omega) with ha|ha
  · rcases he with h|h
    · exact ⟨k,by omega,by omega,by rw [hh,ha,(Dirigir.ocho _).1,h]⟩
    exact ⟨k+1,by omega,by omega,by rw [hh,←Nat.add_assoc,ha,(Dirigir.ocho _).2,h]⟩
  rcases he with h|h
  · exact ⟨k+1,by omega,by omega,by rw [hh,show 453+(k+1)=2*(m+1) by omega,(Dirigir.ocho _).1,h]⟩
  exact ⟨k,by omega,by omega,by rw [hh,ha,(Dirigir.ocho _).2,h]⟩

theorem origen {t k : Nat} (ht : t%2=1) (hk : 768≤k) :
    ∃ r, k≤r ∧ r<k+2^(k-2) ∧ ∀ j,
      z (r+2^(k-2)*j) t%2^k=2^k-fase t := by
  obtain ⟨a,ha,hu,he⟩ := paridad ht k
  have hc := fase_ok t
  have h8 : 8≤2^k := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 3≤k)
  have hm : 2^k%8=0 := Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by omega : 3≤k))
  obtain ⟨i,hi,h⟩ := clase (k:=k-3) (r:=a) (by omega) ht
    (by rw [Nat.sub_add_cancel (by omega : 3≤k)]; omega : 2^k-fase t<2^(k-3+3)) (by omega)
  rw [Nat.sub_add_cancel (by omega : 3≤k)] at h
  have hp : 2^(k-2)=2*2^(k-3) := by rw [←Nat.pow_succ',show (k-3).succ=k-2 by omega]
  refine ⟨a+2*i,by omega,by omega,?_⟩
  intro j
  rw [hp,Nat.add_assoc,Nat.mul_assoc,←Nat.mul_add,h]

theorem familias {t k : Nat} (ht : t%2=1) (hk : 768≤k) :
    ∃ r, k≤r ∧ r<k+2^(k-2+pasos (fase t)) ∧ ∀ j,
      Ventana (r+2^(k-2+pasos (fase t))*j) t (fase t) k := by
  obtain ⟨r,hr,hu,hh⟩ := origen ht hk
  have hz := hh 0
  rw [Nat.mul_zero,Nat.add_zero] at hz
  obtain ⟨v,hv,he⟩ := dentro ht (fase_ok t) hk hr hz
  refine ⟨r+2^(k-2)*v,by omega,?_,?_⟩
  · have := Nat.mul_le_mul_left (2^(k-2)) (show v+1≤2^(pasos (fase t)) from hv)
    rw [Nat.mul_succ,←Nat.pow_add] at this
    omega
  intro j
  rw [Nat.pow_add,Nat.add_assoc,Nat.mul_assoc,←Nat.mul_add]
  exact he j

#print axioms origen
#print axioms familias
end SalidaIndice
