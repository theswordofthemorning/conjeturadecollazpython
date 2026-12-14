/- Separación entre los casos que se retiran y los que se necesitan. -/
import CuatroPuentes
namespace PuentesP
open Copa SieteRelojes Banda Retiro

def Nucleo (b t : Nat) := 2^54*(27*t)-b

theorem inicio {b t : Nat} (hb : b ∈ formas) (ht : 0<t) :
    Nucleo b t+b=2^54*(27*t) ∧ Nucleo b t%27=20 ∧ Nucleo b t%2=0 := by
  have h : ∀ a ∈ formas, a<2^54 ∧ a%27=7 ∧ a%2=0 := by decide
  obtain ⟨hl,hr,hp⟩ := h b hb
  have he : Nucleo b t+b=2^54*(27*t) := Nat.sub_add_cancel
    (Nat.le_trans (Nat.le_of_lt hl) (Nat.le_mul_of_pos_right _ (by omega)))
  have hd : 27 ∣ Nucleo b t+b := by
    rw [he,Nat.mul_left_comm]
    exact Nat.dvd_mul_right _ _
  have hf : 2 ∣ Nucleo b t+b := by
    rw [he]
    exact Nat.dvd_trans (by decide : 2 ∣ 2^54) (Nat.dvd_mul_right _ _)
  refine ⟨he,?_⟩
  clear he
  omega

theorem conserva {x : Nat} (hx : x%27=20) (i : Nat) : destino x i%27=20 := by
  induction i with
  | zero => rwa [Dirigir.destino_cero]
  | succ i ih => rw [SieteRelojes.siguiente]; omega

def Ventana (x : Nat) :=
  ∃ b t i, b ∈ formas ∧ 0<t ∧ i<2^48 ∧ x=destino (Nucleo b t) i

theorem cuatro_de_siete (h : ∀ x, x%27=20 → Ventana x → Acierto x) : Cuatro := by
  intro b hb t ht
  obtain ⟨_,hr,he⟩ := inicio hb ht
  apply Retiro.par_tres (y:=Nucleo b t) _ he
  · intro i hi
    exact h _ (conserva hr i) ⟨b,t,i,hb,ht,hi,rfl⟩
  · omega

def Posiciones (b h : Nat) : Nat :=
  match b,h with
  | 4894, 10 => 173059691147122
  | 4894, 82 => 262210395330590
  | 4894, 136 => 227990908281723
  | 4894, 68 => 224415093300277
  | 4894, 34 => 27280600651990
  | 4894, 316 => 54967595982345
  | 4894, 472 => 177618054068147
  | 4894, 16 => 56555479547047
  | 16180, 10 => 55074734723733
  | 16180, 82 => 144225438907201
  | 16180, 136 => 110005951858334
  | 16180, 68 => 106430136876888
  | 16180, 34 => 190770620939257
  | 16180, 316 => 218457616269612
  | 16180, 472 => 59633097644758
  | 16180, 16 => 220045499834314
  | 628, 10 => 137579556150965
  | 628, 82 => 226730260334433
  | 628, 136 => 192510773285566
  | 628, 68 => 188934958304120
  | 628, 34 => 273275442366489
  | 628, 316 => 19487460986188
  | 628, 472 => 142137919071990
  | 628, 16 => 21075344550890
  | 88, 10 => 281474976710655
  | 88, 82 => 89150704183467
  | 88, 136 => 54931217134600
  | 88, 68 => 51355402153154
  | 88, 34 => 135695886215523
  | 88, 316 => 163382881545878
  | 88, 472 => 4558362921024
  | 88, 16 => 164970765110580
  | 4894, 16180 => 117984956423389
  | 4894, 628 => 35480134996157
  | 4894, 88 => 173059691147123
  | 16180, 4894 => 163490020287267
  | 16180, 628 => 198970155283424
  | 16180, 88 => 55074734723734
  | 628, 4894 => 245994841714499
  | 628, 16180 => 82504821427232
  | 628, 88 => 137579556150966
  | 88, 4894 => 108415285563533
  | 88, 16180 => 226400241986922
  | 88, 628 => 143895420559690
  | _,_ => 0

def Separa (b h : Nat) :=
  let i := Posiciones b h
  let z := potencia (2^56) i*(4*b-1)
  i<2^48 ∧ z%2^51=(4*h-1)%2^51 ∧ z%2^56≠(4*h-1)%2^56

instance (b h : Nat) : Decidable (Separa b h) := by unfold Separa; infer_instance

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem separados : ∀ b ∈ formas, ∀ h ∈ fases, h%2=0 → Separa b h := by
  decide +kernel

#print axioms inicio
#print axioms separados

theorem lejos {b h : Nat} (hb : 0<b) (hc : Separa b h) {i : Nat} (hi : i<2^48) :
    9^i*(4*b-1)%2^56≠(4*h-1)%2^56 := by
  intro he
  obtain ⟨hj,h1,h2⟩ := hc
  rw [potencia_mod] at h1 h2
  have hv : 2^51 ∣ 2^56 := by decide
  rw [Nat.mul_mod,Nat.mod_mod_of_dvd _ hv,← Nat.mul_mod] at h1
  have he' : 9^i*(4*b-1)%2^51=(4*h-1)%2^51 := by
    rw [←Nat.mod_mod_of_dvd _ hv,he,Nat.mod_mod_of_dvd _ hv]
  have hj' := unicos (k:=48) (w:=4*b-1) (by omega) hj hi (h1.trans he'.symm)
  exact h2 (by rw [Nat.mul_mod,Nat.mod_mod,←Nat.mul_mod,hj',he])

theorem fuera54 {x b h i : Nat} (hb : b ∈ formas) (hh : h ∈ fases)
    (hx : 2^54 ∣ x+b) (hp : x%2=0) (hi : i<2^48) : ¬2^54 ∣ destino x i+h := by
  intro hs
  have hb' : 0<b := (show ∀ r ∈ formas, 0<r by decide) b hb
  have hh' := (tabla68 h hh).1
  have hc : h%2=0 := by
    have he : 2 ∣ destino x i+h := Nat.dvd_trans (by decide : 2 ∣ 2^54) hs
    have hf := paridad x i
    clear hx hs
    omega
  apply lejos hb' (separados b hb h hh hc) hi
  have ha := escala x i
  have hm := congrArg (9^i * ·) (show 4*x+1+(4*b-1)=4*(x+b) by omega)
  rw [Nat.mul_add,← ha,Nat.mul_left_comm _ 4] at hm
  obtain ⟨t,ht⟩ := hx
  rw [ht,Nat.mul_left_comm _ (2^54)] at hm
  clear hc hp ht
  omega

theorem disjunta {x h : Nat} (hx : Ventana x) (hh : h ∈ fases) : ¬2^54 ∣ x+h := by
  obtain ⟨b,t,i,hb,ht,hi,rfl⟩ := hx
  obtain ⟨he,_,hp⟩ := inicio hb ht
  exact fuera54 hb hh ⟨_,he⟩ hp hi

theorem libre : (∀ n, 0<n → Llega n) ↔
    ∀ x, x%27=20 → (Ventana x ∨ ¬Cubre x) → Acierto x := by
  constructor
  · intro h x hx _
    exact SieteRelojes.equivalencia.mp h x (by omega)
  intro h
  have hg := cuatro_de_siete (fun x hx hv => h x hx (Or.inl hv))
  apply Veinte.criterio.mpr
  intro k
  by_cases hc : Cubre (P k)
  · exact acierto hg hc
  exact h _ (by unfold P; omega) (Or.inr hc)

def Profunda (x : Nat) := ∃ h ∈ fases, 2^68 ∣ x+h

theorem dieciocho : (∀ n, 0<n → Llega n) ↔
    ∀ x, x%27=20 → ¬Profunda x → Acierto x := by
  constructor
  · intro h x hx _
    exact SieteRelojes.equivalencia.mp h x (by omega)
  intro h
  apply libre.mpr
  intro x hx hu
  apply h x hx
  rintro ⟨b,hb,he⟩
  rcases hu with hv|hc
  · exact disjunta hv hb (Nat.dvd_trans (by decide : 2^54 ∣ 2^68) he)
  obtain ⟨hp,hl,ha,hg⟩ := tabla68 b hb
  exact hc ⟨b,68,1,hp,hl,by decide,by decide,he,ha,hg⟩

#print axioms cuatro_de_siete
#print axioms disjunta
#print axioms libre
#print axioms dieciocho

theorem persiste88 {A : Nat} (ha : 54≤A) :
    ∃ x, x+88=2^A*27 ∧ x%27=20 ∧ Ventana x ∧ ¬Profunda x ∧
      ∀ d i j, 1≤d → d≤7 → i+33≤A → j+33≤A →
        Salidas.iterar i x≠Salidas.iterar j (destino x d) := by
  have hb : 88 ∈ formas := by decide
  have ht : 0<2^(A-54) := Nat.pow_pos (by decide)
  let x := Nucleo 88 (2^(A-54))
  obtain ⟨he,hr,_⟩ := inicio hb ht
  rw [Nat.mul_comm 27,← Nat.mul_assoc,←Nat.pow_add,show 54+(A-54)=A by omega] at he
  have hv : Ventana x := ⟨88,2^(A-54),0,hb,ht,by decide,(Dirigir.destino_cero _).symm⟩
  refine ⟨x,he,hr,hv,?_,?_⟩
  · rintro ⟨b,hh,hs⟩
    exact disjunta hv hh (Nat.dvd_trans (by decide : 2^54 ∣ 2^68) hs)
  intro d i j hd hu hi hj
  exact Fuego.prefijo (h:=88) (by decide) hd hu he (by decide) hi hj

#print axioms persiste88
end PuentesP
