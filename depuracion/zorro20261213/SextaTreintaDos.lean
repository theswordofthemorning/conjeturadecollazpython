/- El sexto padre tiene el mismo prefijo de paridades desde 16 pero
   el visitante llega en 35 pasos. -/
import AlcanceTreintaDos
namespace RamaImpar.Dos
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 11000000
set_option maxRecDepth 24000
attribute [local irreducible] iterar peso T QuinceMenos.pendientes

def sexta (t : Nat) := 33226544239+9*2^32*t

theorem marcaSexta (t : Nat) :
    iterar 16 (sexta t)=89812967417+104485552128*t := by
  have v := (alzarNueve 16 33226544239 (65536*t)).1
  rw [show iterar 16 33226544239=89812967417 by decide +kernel,
      show peso 16 33226544239=11 by decide +kernel] at v
  unfold sexta
  rw [show 9*2^32*t=9*2^16*(65536*t) by omega,v]
  omega

theorem exteriorSexta (t : Nat) : ¬Gana (sexta t) := by
  have e := marcaSexta t
  rintro ⟨k,d,q,r,u,m,j,a,_,o,l,_,_,x,_,v,w⟩
  have f : k+d<2 := by
    by_cases b : 2≤k+d
    · obtain ⟨z,h⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 2 b)
        (show 2^(k+d) ∣ iterar 16 (sexta t)+1 from ⟨_,x⟩)
      omega
    omega
  have hk : k=1 := by omega
  have hd : d=0 := by omega
  subst d k
  rw [Nat.pow_zero,Nat.one_mul] at v
  have cb : r=4092+32768*(r/32768) := by omega
  have p := List.all_eq_true.mp residuos32 (r/32768) (List.mem_range.mpr (by omega))
  dsimp only at p
  rw [←cb,bne_iff_ne] at p
  exact p w.1

theorem paridadSexta {i : Nat} (t : Nat) (l : 16≤i) (b : i<32) :
    iterar i (sexta t)%2=iterar i (familia32 0)%2 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  have v : iterar 16 (sexta t)=iterar 16 (familia32 0)+2^16*(1252716+1594323*t) := by
    rw [marcaSexta,show iterar 16 (familia32 0)=7714971641 by decide +kernel]
    omega
  rw [Salidas.sumar,Salidas.sumar 16 j,v]
  exact paridadAlzada (by omega)

theorem vecinoSexta (t : Nat) :
    let m := 29534705991+34359738368*t
    m<sexta t ∧ iterar 35 m+1=iterar 32 (sexta t) ∧
    Listo (sexta t) 32 (peso 32 (sexta t)+2) (iterar 32 (sexta t)-1) := by
  dsimp only
  unfold sexta
  have a := alzarNueve 32 33226544239 t
  rw [show iterar 32 33226544239=242768825372 by decide +kernel,
      show peso 32 33226544239=22 by decide +kernel] at a
  have b := alzar 35 29534705991 t
  rw [show iterar 35 29534705991=242768825371 by decide +kernel,
      show peso 35 29534705991=24 by decide +kernel,
      show 2^35=34359738368 by decide] at b
  refine ⟨by omega,by omega,29534705991+34359738368*t,35,by omega,by omega,?_⟩
  unfold Alcanza
  rw [a.2,b.2]
  exact ⟨by omega,by decide,by decide⟩

theorem separadaSexta (t : Nat) : Separados (sexta t) 32 ∧ iterar 31 (sexta t)%2=1 := by
  have v := separada32 0
  refine ⟨?_,(paridadSexta t (by decide) (by decide)).trans v.2⟩
  intro i l h f
  rw [paridadSexta t l h] at f
  obtain ⟨u,c⟩ := v.1 i l h f
  refine ⟨u,?_⟩
  intro j p b z
  rw [paridadSexta t p (by omega)] at z
  exact c j p b z

theorem prefijoSexta {L q t : Nat} (e : iterar 32 (sexta t)+1=2^(L+1)*q) :
    Separados (sexta t) (32+(L+1)+1) := by
  obtain ⟨a,f⟩ := separadaSexta t
  have c : ∀ i, 32≤i → i<32+(L+1) → iterar i (sexta t)%2=1 := by
    intro i u l
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le u
    rw [Salidas.sumar]
    exact (racha _ _).mpr ⟨q,e⟩ i (by omega)
  intro i b g r
  by_cases y : i<32
  · exact a i b y r
  have v : 32+(L+1)≤i := by
    by_cases d : i<32+(L+1)
    · have := c i (by omega) d; omega
    omega
  refine ⟨by omega,?_⟩
  intro j h l u
  by_cases z : j<32
  · by_cases w : j=31
    · subst j; omega
    omega
  have := c j (by omega) (by omega)
  omega

theorem primeraSexta {L q t : Nat} (e : iterar 32 (sexta t)+1=2^(L+1)*q)
    (d : 3^(L+1)*q%4=1) :
    (∀ h, 16<h → h<32+(L+1+2) → Falla (sexta t) h) ∧
    Directa (sexta t) (32+(L+1+2)) ∧
    iterar (35+(L+1+2)) (29534705991+34359738368*t)=iterar (32+(L+1+2)) (sexta t) := by
  have p : sexta t%589824 ∈ QuinceMenos.pendientes := by
    rw [show sexta t%589824=578671 by unfold sexta; omega]
    decide +kernel
  have v := vecinoSexta t
  have f := (dosDesdeMenosUno e d).1
  have a : iterar 32 (sexta t)-1=iterar 35 (29534705991+34359738368*t) := by
    rw [←v.2.1,Nat.add_sub_cancel]
  rw [a,←Salidas.sumar,←Salidas.sumar] at f
  exact ⟨fun h l u => prefijoVariable p (prefijoSexta e) h l (by omega),
    cierraDesdeVecino v.2.2 e d,f⟩

theorem abundaSexta (L K : Nat) :
    ∃ t q, K<t ∧ iterar 32 (sexta t)+1=2^(L+1)*q ∧ 3^(L+1)*q%4=1 := by
  let a := iterar 32 33226544239+1
  let p := peso 32 33226544239+2
  obtain ⟨b,x,u⟩ := ajustar (a+3^p*(K+1)) (2^(L+1)*3^(L+1)) (3^p) (L+1+2) (imparTres _)
  refine ⟨K+1+b,3^(L+1)+4*x,by omega,?_,?_⟩
  · unfold sexta
    rw [(alzarNueve 32 _ _).1]
    change iterar 32 33226544239+3^p*(K+1+b)+1=_
    rw [Nat.mul_add, Nat.mul_add (2^(L+1))]
    rw [Nat.pow_add 2 _ 2,Nat.mul_assoc,show 2^2=4 by decide] at u
    unfold a at u
    omega
  · have := imparTres (L+1)
    rw [Nat.mul_mod]
    rcases show 3^(L+1)%4=1 ∨ 3^(L+1)%4=3 by omega with h|h <;> rw [h] <;> omega

#print axioms exteriorSexta
#print axioms vecinoSexta
#print axioms primeraSexta
#print axioms abundaSexta
end RamaImpar.Dos
