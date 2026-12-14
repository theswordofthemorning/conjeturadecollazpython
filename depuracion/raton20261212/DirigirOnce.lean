/- El parámetro libre se prolonga un bit a la vez. La construcción
   sincroniza todos los miembros de una clase, con el mismo reloj. -/
import CadenaOnce
import TresUnos
namespace Dirigir
open Salidas TresUnos

def Unir (L a b p c : Nat) :=
  ∃ l w, l≤L ∧ w<2^l ∧ ∀ t,
    iterar l (a+c*(w+2^l*t))=iterar l (b+p*c*(w+2^l*t))

theorem ampliar {L M a b p c : Nat} (h : Unir L a b p c) (hm : L≤M) :
    Unir M a b p c := by
  obtain ⟨l,w,hl,hw,ht⟩ := h
  exact ⟨l,w,by omega,hw,ht⟩

theorem simetria {L a b c : Nat} (h : Unir L a b 1 c) : Unir L b a 1 c := by
  obtain ⟨l,w,hl,hw,ht⟩ := h
  simp only [Nat.one_mul] at ht
  exact ⟨l,w,hl,hw,fun t => by rw [Nat.one_mul]; exact (ht t).symm⟩

theorem hay_resto (e a c r : Nat) (hc : c%2=1) (hr : r<2^e) :
    ∃ w, w<2^e ∧ (a+c*w)%2^e=r := by
  obtain ⟨v,m,hm,hv⟩ := Demora.elegir e c (a+2^e-r) hc (by omega)
  refine ⟨v%2^e, Nat.mod_lt _ (Nat.two_pow_pos e), ?_⟩
  rw [Nat.add_mod, Nat.mul_mod_mod, ←Nat.add_mod]
  have he : a+c*v+2^e=r+2^e*m := by omega
  have ht := congrArg (· % 2^e) he
  rwa [Nat.add_mod_right,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr] at ht

theorem anteponer {l w x y a b p c u v p' L : Nat}
    (hw : w<2^l) (hx : a+c*w=x) (hy : b+p*c*w=y)
    (hu : peso l x=u) (hv : peso l y=v) (hp : 3^v*p=p'*3^u)
    (h : Unir L (iterar l x) (iterar l y) p' (3^u*c)) :
    Unir (l+L) a b p c := by
  obtain ⟨s,k,hs,hk,ht⟩ := h
  refine ⟨l+s,w+2^l*k,by omega,?_,?_⟩
  · have := Nat.mul_le_mul_left (2^l) (show k+1≤2^s by omega)
    rw [Nat.mul_succ] at this
    rw [Nat.pow_add]
    omega
  intro t
  rw [Nat.pow_add,Nat.mul_assoc (2^l) (2^s),Nat.add_assoc w,←Nat.mul_add]
  let z := k+2^s*t
  have h1 : a+c*(w+2^l*z)=x+2^l*(c*z) := by
    rw [Nat.mul_add,←Nat.add_assoc,hx,Nat.mul_left_comm]
  have h2 : b+p*c*(w+2^l*z)=y+2^l*(p*c*z) := by
    rw [Nat.mul_add,←Nat.add_assoc,hy,Nat.mul_left_comm]
  rw [h1,h2,sumar,sumar l s (y+_),trasladar,trasladar,hu,hv,←Nat.mul_assoc (3^u),
    ←Nat.mul_assoc (3^v),←Nat.mul_assoc (3^v),hp,Nat.mul_assoc p' (3^u)]
  exact ht t

theorem dos_pasos (x : Nat) :
    iterar 2 (4*x+1)=3*x+1 ∧ peso 2 (4*x+1)=1 ∧
    iterar 2 (4*x+2)=3*x+2 ∧ peso 2 (4*x+2)=1 := by
  simp only [peso,iterar]
  rw [paso (x:=4*x+1) (6*x+2) (by omega),paso (3*x+1) (by omega),
      paso (x:=4*x+2) (2*x+1) (by omega),paso (3*x+2) (by omega)]
  omega

theorem vecinos (a c : Nat) (hc : c%2=1) : Unir 3 a (a+1) 1 c := by
  obtain ⟨w,hw,hx⟩ := hay_resto 3 a c 4 hc (by decide)
  let z := (a+c*w)/8
  have hs : iterar 3 (8*z+4)=iterar 3 (8*z+5) ∧
      peso 3 (8*z+4)=1 ∧ peso 3 (8*z+5)=1 := by
    simp only [peso,iterar]
    rw [paso (x:=8*z+4) (4*z+2) (by omega),paso (x:=4*z+2) (2*z+1) (by omega),
        paso (x:=2*z+1) (3*z+2) (by omega),paso (x:=8*z+5) (12*z+8) (by omega),
        paso (x:=12*z+8) (6*z+4) (by omega),paso (x:=6*z+4) (3*z+2) (by omega)]
    omega
  refine anteponer (p':=1) (L:=0) hw (x:=8*z+4) (y:=8*z+5)
    (by unfold z; omega) (by rw [Nat.one_mul]; unfold z; omega)
    hs.2.1 hs.2.2 rfl ?_
  exact ⟨0,0,by decide,by decide,fun t => by simp only [hs.1,Nat.one_mul]⟩

theorem par {L a b c : Nat} (hc : c%2=1) (hab : a%2=b%2)
    (h : ∀ u v, 2*v+a=2*u+b → Unir L u v 1 c) :
    Unir (1+L) a b 1 c := by
  obtain ⟨w,hw,he⟩ := hay_resto 1 a c 0 hc (by decide)
  let x := a+c*w
  let y := b+c*w
  have hx : x%2=0 := he
  have hy : y%2=0 := by unfold x at hx; unfold y; omega
  refine anteponer (p':=1) hw (x:=x) (y:=y) rfl (by rw [Nat.one_mul])
    (u:=0) (v:=0) (by simp [peso,hx]) (by simp [peso,hy]) rfl ?_
  simp only [iterar,Nat.pow_zero,Nat.one_mul]
  rw [paso (x:=x) (x/2) (by omega), paso (x:=y) (y/2) (by omega)]
  apply h
  unfold x y at *
  omega

theorem cerrar_base (a b c : Nat) (hc : c%2=1) (hab : a≤b) (hb : b≤a+2) :
    Unir 4 a b 1 c := by
  rcases (show b=a ∨ b=a+1 ∨ b=a+2 by omega) with h|h|h
  · subst b
    exact ⟨0,0,by decide,by decide,fun t => by simp⟩
  · subst b
    exact ampliar (vecinos a c hc) (by decide)
  · apply par (L:=3) hc (by omega)
    intro u v hv
    rw [show v=u+1 by omega]
    exact vecinos _ _ hc

theorem contraer {L a b c : Nat} (hc : c%2=1) (hab : a+2<b)
    (h : ∀ u v d, d%2=1 → u≤v → 4*(v-u-1)≤3*(b-a-1) → Unir L u v 1 d) :
    Unir (2+L) a b 1 c := by
  by_cases he : a%2=b%2
  · refine ampliar (par (L:=L) hc he ?_) (by omega)
    intro u v hv
    exact h u v c hc (by omega) (by omega)
  have h3 : (3^1*c)%2=1 := by rw [Nat.mul_mod,hc]
  rcases (show (b-a)%4=1 ∨ (b-a)%4=3 by omega) with hg|hg
  · obtain ⟨w,hw,ha⟩ := hay_resto 2 a c 1 hc (by decide)
    let x := (a+c*w)/4
    let y := (b+c*w)/4
    have hx : a+c*w=4*x+1 := by unfold x; omega
    have hy : b+c*w=4*y+2 := by unfold y; omega
    refine anteponer (p':=1) hw hx (by rw [Nat.one_mul]; exact hy)
      (dos_pasos x).2.1 (dos_pasos y).2.2.2 rfl ?_
    rw [(dos_pasos x).1,(dos_pasos y).2.2.1]
    exact h _ _ _ h3 (by omega) (by omega)
  · obtain ⟨w,hw,ha⟩ := hay_resto 2 a c 2 hc (by decide)
    let x := (a+c*w)/4
    let y := (b+c*w)/4
    have hx : a+c*w=4*x+2 := by unfold x; omega
    have hy : b+c*w=4*y+1 := by unfold y; omega
    refine anteponer (p':=1) hw hx (by rw [Nat.one_mul]; exact hy)
      (dos_pasos x).2.2.2 (dos_pasos y).2.1 rfl ?_
    rw [(dos_pasos x).2.2.1,(dos_pasos y).1]
    exact h _ _ _ h3 (by omega) (by omega)

theorem cerrar (n a b c : Nat) (hc : c%2=1) (hab : a≤b)
    (hp : 3^n*(b-a-1)≤4^n) : Unir (2*n+4) a b 1 c := by
  induction n generalizing a b c with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at hp
    exact cerrar_base a b c hc hab (by omega)
  | succ n ih =>
    by_cases h : b≤a+2
    · exact ampliar (cerrar_base a b c hc hab h) (by omega)
    rw [show 2*(n+1)+4=2+(2*n+4) by omega]
    apply contraer hc (by omega)
    intro u v d hd huv hv
    apply ih u v d hd huv
    have hs := Nat.mul_le_mul_left (3^n) hv
    rw [Nat.pow_succ, Nat.pow_succ' (m:=4),Nat.mul_assoc] at hp
    rw [Nat.mul_left_comm] at hs
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans hs hp) (by decide)

theorem igual_peso (r a b c : Nat) (hc : c%2=1)
    (ha : a≤b+2^r) (hb : b≤a+2^r) : Unir (6*r+4) a b 1 c := by
  have hs : 3^(3*r)*2^r≤4^(3*r) := by
    rw [Nat.pow_mul,Nat.pow_mul,←Nat.mul_pow]
    exact Nat.pow_le_pow_left (by decide) r
  rw [show 6*r=2*(3*r) by omega]
  rcases (show a≤b ∨ b≤a by omega) with he|he
  · exact cerrar _ _ _ _ hc he (Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) hs)
  · exact simetria (cerrar _ _ _ _ hc he (Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) hs))

#print axioms igual_peso


def Cerca (E p a b : Nat) := b+p≤p*a+E ∧ p*a+p≤b+E

def Termina (L E p : Nat) := ∀ a b c, c%2=1 → Cerca E p a b → Unir L a b p c

theorem paridades (a b c p w : Nat) (hp : p%2=1) :
    (a+c*w)%2=(b+p*c*w)%2 ↔ a%2=b%2 := by
  have h : p*c*w%2=c*w%2 := by
    rw [Nat.mul_assoc,Nat.mul_mod,hp,Nat.one_mul,Nat.mod_mod]
  omega

theorem mover {a b c p w E : Nat} (h : Cerca E p a b) :
    Cerca E p (a+c*w) (b+p*c*w) := by
  unfold Cerca at *
  rw [Nat.mul_add,Nat.mul_assoc]
  omega

theorem salto {a b c p E L : Nat} (hp : p%2=1) (hc : c%2=1)
    (hd : a%2≠b%2) (ht : Cerca (2*E) (3*p) a b) (h : Termina L E p) :
    Unir (1+L) a b (3*p) c := by
  obtain ⟨w,hw,hx⟩ := hay_resto 1 a c 1 hc (by decide)
  let x := a+c*w
  let y := b+3*p*c*w
  have hg : (3*p)%2=1 := by rw [Nat.mul_mod,hp]
  have hh : x%2≠y%2 := fun he => hd ((paridades a b c (3*p) w hg).mp he)
  have hy : y%2=0 := by change x%2=1 at hx; omega
  change x%2=1 at hx
  refine anteponer (p':=p) hw (x:=x) (y:=y) rfl rfl (u:=1) (v:=0)
    (by simp [peso,hx]) (by simp [peso,hy]) (by simp [Nat.mul_comm]) ?_
  apply h
  · rw [Nat.mul_mod,hc]
  have he : Cerca (2*E) (3*p) x y := mover ht
  have hx1 : 2*iterar 1 x=3*x+1 := by simp [iterar,T,hx]; omega
  have hy1 : 2*iterar 1 y=y := by simp [iterar,T,hy]; omega
  have hi : 2*(p*iterar 1 x)=3*p*x+p := by
    rw [Nat.mul_left_comm, hx1, Nat.mul_add, Nat.mul_one,
        Nat.mul_left_comm p 3, Nat.mul_assoc 3]
  unfold Cerca at *
  omega


theorem cancelar_suma {a b c m : Nat} (h : (a+c)%m=(b+c)%m) : a%m=b%m := by
  obtain ⟨u,v,hv⟩ := Nat.mod_eq_mod_iff.mp h
  exact Nat.mod_eq_mod_iff.mpr ⟨u,v,by omega⟩

theorem multiplicar_dos {a b m : Nat} (h : a%m=b%m) :
    (2*a)%(2*m)=(2*b)%(2*m) := by
  rw [Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,h]

theorem preparar_pares {p E L : Nat} (hp : p%2=1) (h : Termina L E p)
    (n a b c : Nat) (hc : c%2=1) (ht : Cerca (2*E) (3*p) a b)
    (hd : b%2^(n+1)≠(3*p*a)%2^(n+1)) : Unir (n+1+L) a b (3*p) c := by
  have hp3 : (3*p)%2=1 := by rw [Nat.mul_mod,hp]
  induction n generalizing a b with
  | zero =>
    have hr : a%2≠b%2 := by
      simp only [Nat.mul_mod (3*p) a,hp3,Nat.one_mul,Nat.mod_mod] at hd
      exact Ne.symm hd
    exact salto hp hc hr ht h
  | succ n ih =>
    by_cases he : a%2=b%2
    · obtain ⟨w,hw,hx⟩ := hay_resto 1 a c 0 hc (by decide)
      let x := a+c*w
      let y := b+3*p*c*w
      change x%2=0 at hx
      have hy : y%2=0 := ((paridades a b c (3*p) w hp3).mpr he).symm.trans hx
      rw [show n+1+1+L=1+(n+1+L) by omega]
      refine anteponer (p':=3*p) hw (x:=x) (y:=y) rfl rfl (u:=0) (v:=0)
        (by simp [peso,hx]) (by simp [peso,hy]) (by simp) ?_
      simp only [iterar,Nat.pow_zero,Nat.one_mul]
      have hx' : 2*(3*p*T x)=3*p*x := by
        rw [Nat.mul_left_comm, show 2*T x=x by simp [T,hx]; omega]
      have hy' : 2*T y=y := by simp [T,hy]; omega
      apply ih
      · have hs : Cerca (2*E) (3*p) x y := mover ht
        unfold Cerca at *
        omega
      · intro hh
        apply hd
        have hg := multiplicar_dos hh
        rw [hy',hx'] at hg
        unfold x y at hg
        rw [Nat.mul_add (3*p), ←Nat.mul_assoc (3*p) c] at hg
        rw [Nat.pow_succ']
        exact cancelar_suma hg
    · exact ampliar (salto hp hc he ht h) (by omega)

theorem preparar {p E L : Nat} (hp : p%2=1) (h : Termina L E p) (n : Nat)
    (hn : (3*p)%2^(n+1)≠1) : Termina (n+1+L) E (3*p) := by
  intro a b c hc ht
  have hp3 : (3*p)%2=1 := by rw [Nat.mul_mod,hp]
  by_cases hd : b%2^(n+1)=(3*p*a)%2^(n+1)
  · cases n with
    | zero => exact False.elim (hn hp3)
    | succ n =>
      have he : a%2=b%2 := by
        have hdv := Nat.pow_dvd_pow 2 (show 1≤n+1+1 by omega)
        have hh := congrArg (· % 2^1) hd
        rw [Nat.mod_mod_of_dvd _ hdv,Nat.mod_mod_of_dvd _ hdv,Nat.pow_one,
            Nat.mul_mod (3*p) a,hp3,Nat.one_mul,Nat.mod_mod] at hh
        exact hh.symm
      obtain ⟨w,hw,hx⟩ := hay_resto 1 a c 1 hc (by decide)
      let x := a+c*w
      let y := b+3*p*c*w
      change x%2=1 at hx
      have hy : y%2=1 := ((paridades a b c (3*p) w hp3).mpr he).symm.trans hx
      rw [show n+1+1+L=1+(n+1+L) by omega]
      refine anteponer (p':=3*p) hw (x:=x) (y:=y) rfl rfl (u:=1) (v:=1)
        (by simp [peso,hx]) (by simp [peso,hy]) (by rw [Nat.mul_comm]) ?_
      simp only [iterar,Nat.pow_one]
      have hx' : 2*(3*p*T x)=3*(3*p*x)+3*p := by
        rw [Nat.mul_left_comm,show 2*T x=3*x+1 by simp [T,hx]; omega,
            Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (3*p) 3]
      have hy' : 2*T y=3*y+1 := by simp [T,hy]; omega
      apply preparar_pares hp h n
      · rw [Nat.mul_mod,hc]
      · have hs : Cerca E (3*p) x y := mover ht
        unfold Cerca at *
        omega
      · intro hh
        have hg := multiplicar_dos hh
        rw [hy',hx',←Nat.pow_succ'] at hg
        have hyx : y%2^(n+1+1)=(3*p*x)%2^(n+1+1) := by
          unfold x y
          rw [Nat.mul_add,←Nat.mul_assoc (3*p) c]
          exact Nat.add_mod_eq_add_mod_right _ hd
        have hf : (3*y)%2^(n+1+1)=(3*(3*p*x))%2^(n+1+1) := by
          rw [Nat.mul_mod 3 y,Nat.mul_mod 3 (3*p*x),hyx]
        have hj := (Nat.add_mod_eq_add_mod_right 1 hf).symm.trans hg
        rw [Nat.add_comm _ 1,Nat.add_comm _ (3*p)] at hj
        have ho := (cancelar_suma hj).symm
        have hpos := Nat.two_pow_pos (n+1)
        rw [Nat.mod_eq_of_lt (by rw [Nat.pow_succ']; omega : 1<2^(n+1+1))] at ho
        exact hn ho
  · exact preparar_pares hp h n a b c hc (by unfold Cerca at *; omega) hd

#print axioms preparar


def techo (n : Nat) : Nat :=
  if n=0 then 0 else if n%2=1 then 1 else 2+techo (n/2)
termination_by n
decreasing_by omega

theorem techo_par (m : Nat) (hm : 0<m) : techo (2*m)=2+techo m := by
  rw [techo,if_neg (by omega),if_neg (by omega),show 2*m/2=m by omega]

theorem techo_impar (m : Nat) : techo (2*m+1)=1 := by
  rw [techo,if_neg (by omega),if_pos (by omega)]

def suma : Nat → Nat
  | 0 => 0
  | m+1 => suma m+techo (m+1)

theorem mitad (m : Nat) : suma (2*m)=suma m+3*m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.mul_succ,show 2*m+2=2*m+1+1 by omega, suma,
        suma, techo_impar,show 2*m+1+1=2*(m+1) by omega,
        techo_par _ (by omega),ih,suma]
    omega

theorem suma_lineal (n : Nat) : suma n≤3*n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hz : n=0
    · subst n; decide
    let m := n/2
    have hs := ih m (by unfold m; omega)
    rcases (show n=2*m ∨ n=2*m+1 by unfold m; omega) with he|he
    · rw [he,mitad]; omega
    · rw [he,suma,techo_impar,mitad]; omega

theorem ocho (m : Nat) : 3^(2*m)%8=1 ∧ 3^(2*m+1)%8=3 := by
  have h : 3^(2*m)%8=1 := by rw [Nat.pow_mul,Nat.pow_mod]; simp
  exact ⟨h,by rw [Nat.pow_succ,Nat.mul_mod,h]⟩

theorem factor_dos (m : Nat) : ∃ u v, u*v=4 ∧ (3^m+1)/u%2=1 ∧
    u*((3^m+1)/u)=3^m+1 := by
  rcases (show m=2*(m/2) ∨ m=2*(m/2)+1 by omega) with he|he
  · rw [he]
    have h := (ocho (m/2)).1
    exact ⟨2,2,rfl,by omega,by omega⟩
  · rw [he]
    have h := (ocho (m/2)).2
    exact ⟨4,1,rfl,by omega,by omega⟩

theorem no_divide (n : Nat) (hn : 0<n) : ¬ 2^(techo n+1) ∣ 3^n-1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    let m := n/2
    rcases (show n=2*m ∨ n=2*m+1 by unfold m; omega) with he|he
    · rw [he,techo_par m (by omega),Nat.add_assoc,Nat.pow_add,Nat.mul_comm 2 m,Nat.pow_mul]
      intro hd
      obtain ⟨u,v,hv,ho,hu⟩ := factor_dos m
      have ht : (3^m)^2-1=(3^m+1)*(3^m-1) := by
        have hp : 0<3^m := Nat.pow_pos (by decide)
        rw [Nat.pow_two,Nat.mul_sub,Nat.mul_one,Nat.add_mul,Nat.one_mul]
        omega
      rw [ht,←hu,Nat.mul_assoc u,show 2^2=u*v from hv.symm,Nat.mul_assoc u] at hd
      obtain ⟨j,hj⟩ := hd
      rw [Nat.mul_assoc u] at hj
      have hp : 0<u := Nat.pos_of_mul_pos_right (by omega : 0<u*v)
      have hf := Nat.mul_left_cancel hp hj
      rw [Nat.mul_assoc v,Nat.mul_left_comm v] at hf
      exact ih m (by unfold m; omega) (by omega)
        (Transporte.cancelar_impar _ _ _ ho ⟨_,hf⟩)
    · rw [he,techo_impar]
      have h := (ocho m).2
      change ¬4 ∣ 3^(2*m+1)-1
      rintro ⟨z,hz⟩
      exact (show ∀ x y : Nat, x%8=3 → x-1=4*y → False by intros; omega) _ _ h hz

theorem distingue (n : Nat) (hn : 0<n) : 3^n%2^(techo n+1)≠1 := by
  intro he
  have hg := Nat.mod_add_div (3^n) (2^(techo n+1))
  exact no_divide n hn ⟨_,show 3^n-1=2^(techo n+1)*(3^n/2^(techo n+1)) by omega⟩

theorem niveles (g r : Nat) : Termina (suma g+g+(6*r+4)) (2^r) (3^g) := by
  induction g with
  | zero =>
    intro a b c hc ht
    unfold Cerca at ht
    simp only [Nat.pow_zero,Nat.one_mul] at ht
    simp only [suma,Nat.zero_add,Nat.pow_zero]
    exact igual_peso r a b c hc (by omega) (by omega)
  | succ g ih =>
    rw [suma,Nat.pow_succ',show suma g+techo (g+1)+(g+1)+(6*r+4)=
        techo (g+1)+1+(suma g+g+(6*r+4)) by omega]
    exact preparar (by rw [Nat.pow_mod]; simp) ih _ (by rw [←Nat.pow_succ']; exact distingue (g+1) (by omega))

theorem dirigir (g r a b c : Nat) (hc : c%2=1) (ht : Cerca (2^r) (3^g) a b) :
    Unir (4*g+6*r+4) a b (3^g) c := by
  exact ampliar (niveles g r a b c hc ht) (by have := suma_lineal g; omega)

#print axioms suma_lineal
#print axioms distingue
#print axioms dirigir
end Dirigir
