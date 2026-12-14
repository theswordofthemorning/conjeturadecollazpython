/- Cuando la barrera se alcanza al primer paso permitido. -/
import BarreraMersenne
namespace PruebaM
open Salidas Copa TresUnos

def Ficha (k d a r : Nat) :=
  a<2^k ∧ 3^d*(a+1)=2^k*r+1 ∧ peso k a=d+1 ∧ iterar k a=3*r+1

theorem adelanto {k d a r b z : Nat} (hf : Ficha k d a r) (hb : k+d+1≤b)
    (hz : Z b=2^k*z) : iterar k (Z (b-d))=3*z+1 := by
  obtain ⟨ha,hr,hp,hi⟩ := hf
  have he : 3^d*(Z (b-d)+1)=2^k*z+1 := by
    rw [suma_uno,←Nat.pow_add,Nat.add_sub_of_le (by omega),←hz,suma_uno]
  have hl : a≤Z (b-d) := by
    have H : 2^k≤3^(b-d) := Nat.le_trans (Nat.pow_le_pow_left (by decide) k)
      (Nat.pow_le_pow_right (by decide) (by omega))
    have := suma_uno (b-d)
    omega
  have hh : 3^d*(Z (b-d)-a)=2^k*(z-r) := by
    rw [Nat.mul_sub,Nat.mul_sub]
    rw [Nat.mul_add,Nat.mul_one] at he hr
    omega
  have hd : 2^k ∣ Z (b-d)-a := Transporte.cancelar_impar k (3^d) _
    (by rw [Nat.pow_mod]; simp) ⟨_,hh⟩
  obtain ⟨u,hu⟩ := hd
  have hx : Z (b-d)=a+2^k*u := by omega
  have hu' : z=r+3^d*u := by
    rw [hx, Nat.add_right_comm, Nat.mul_add,hr, Nat.mul_left_comm] at he
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2) (n:=k))
    rw [Nat.mul_add]
    omega
  rw [hx,trasladar,hi,hp,Nat.pow_succ',Nat.mul_assoc,hu']
  omega

theorem optimo {k d a r b z : Nat} (hf : Ficha k d a r) (hb : k+d+1≤b)
    (hz : Z b=2^k*z) (ho : z%2=1) :
    iterar (k+1) (Z b)=iterar (k+1) (Z (b-d)) := by
  have hg := adelanto hf hb hz
  rw [sumar,sumar k 1 (Z (b-d)),hg,hz,dobles]
  change T z=T (3*z+1)
  unfold T
  rw [if_neg (by omega : ¬z%2=0),if_pos (by omega : (3*z+1)%2=0)]

#print axioms optimo

theorem altura_exacta (k m : Nat) :
    ∃ u, 3^(2^(k+1)*(2*m+1))=2^(k+3)*u+1 ∧ u%2=1 := by
  induction k with
  | zero =>
    induction m with
    | zero => exact ⟨1,by decide,by decide⟩
    | succ m ih =>
      obtain ⟨u,hu,ho⟩ := ih
      refine ⟨81*u+10,?_,by omega⟩
      rw [show 2^(0+1)*(2*(m+1)+1)=2^(0+1)*(2*m+1)+4 by omega,Nat.pow_add,hu]
      omega
  | succ k ih =>
    obtain ⟨u,hu,ho⟩ := ih
    refine ⟨u+2^(k+2)*(u*u),?_,?_⟩
    · rw [show 2^(k+1+1)*(2*m+1)=2^(k+1)*(2*m+1)+2^(k+1)*(2*m+1) by
        rw [Nat.pow_succ' (n:=k+1),Nat.mul_assoc,Nat.two_mul],Nat.pow_add,hu,
        Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,Nat.mul_mul_mul_comm,
        show 2^(k+3)*2^(k+3)=2^(k+1+3)*2^(k+2) by
          rw [←Nat.pow_add,←Nat.pow_add,show k+3+(k+3)=k+1+3+(k+2) by omega],
        Nat.mul_assoc,Nat.mul_add,show 2^(k+1+3)*u=2^(k+3)*u+2^(k+3)*u by
          rw [show k+1+3=k+3+1 by omega,Nat.pow_succ',Nat.mul_assoc,Nat.two_mul]]
      omega
    rw [Nat.pow_succ',Nat.mul_assoc]
    omega

def Exacta (k d : Nat) := ∃ a r, Ficha k d a r

instance (k d a r : Nat) : Decidable (Ficha k d a r) := by unfold Ficha; infer_instance

def pares : List (Nat × Nat) :=
  [(7,2),(13,4),(17,6),(21,8),(28,12),(31,10),(49,22),(65,24),(65,26),
   (70,36),(81,44),(85,46),(91,40),(101,48),(101,50),(119,54),(119,62)]

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem diecisiete : ∀ h ∈ pares, Exacta h.1 h.2 := by
  intro h hh
  simp only [pares,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨56,4,by decide +kernel⟩
  · exact ⟨2224,22,by decide +kernel⟩
  · exact ⟨23912,133,by decide +kernel⟩
  · exact ⟨1444448,4519,by decide +kernel⟩
  · exact ⟨180450576,357251,by decide +kernel⟩
  · exact ⟨818748824,22513,by decide +kernel⟩
  · exact ⟨532782480548904,29699405212,by decide +kernel⟩
  · exact ⟨2978689951600380704,22802669647,by decide +kernel⟩
  · exact ⟨12628794932650854488,870091279090,by decide +kernel⟩
  · exact ⟨62098535381918700080,7894903586528075,by decide +kernel⟩
  · exact ⟨1030408176040384102993552,419676696730706217796,by decide +kernel⟩
  · exact ⟨37725515296459617002302536,8642975187652267426321,by decide +kernel⟩
  · exact ⟨847504180255716750756781024,4161620099406929413,by decide +kernel⟩
  · exact ⟨489845889421569921718657538624,15411685305063888926062,by decide +kernel⟩
  · exact ⟨899527721198994036744319641208,254711014535681418516145,by decide +kernel⟩
  · exact ⟨510258079810733195481637629028016552,44644520336256179722581262,by decide +kernel⟩
  · exact ⟨117380470604980494376891621022915336,67382039969856645301194396964,by decide +kernel⟩

theorem borde {k d : Nat} (hf : (k,d) ∈ pares) (m : Nat) :
    let b := 2^(k-2)*(2*m+1)
    iterar (k+1) (Z b)=iterar (k+1) (Z (b-d)) ∧
    (∀ c i j, c+1<b → i≤k → j≤k → iterar i (Z b)≠iterar j (Z c)) := by
  intro b
  have cotas : ∀ h ∈ pares, 3≤h.1 ∧ h.1+h.2+1≤2^(h.1-2) ∧ 3*h.1<2^(h.1-2) := by
    decide +kernel
  have H : 3≤k ∧ k+d+1≤2^(k-2) ∧ 3*k<2^(k-2) := cotas _ hf
  have hb : 2^(k-2)≤b := Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨u,he,ho⟩ := altura_exacta (k-3) m
  rw [show k-3+1=k-2 by omega,show k-3+3=k by omega] at he
  have hz : Z b=2^k*u := by unfold Z b; rw [he,Nat.add_sub_cancel]
  obtain ⟨a,r,hr⟩ := diecisiete _ hf
  refine ⟨optimo (a:=a) (r:=r) hr (by omega) hz ho,?_⟩
  intro c i j hc hi hj
  exact barrera (by omega) ⟨u,hz⟩ hc hi hj

theorem par_nueve (n : Nat) :
    Alturas.Primero (PuentesP.Nucleo 16180 (9^n)) ↔ Junta (Z (32+2*n)) (Z (36+2*n)) := by
  simpa [Nat.pow_mul] using par (2*n)

theorem ajustar {n b k : Nat} (hb : 36+2*n=b) (he : iterar k (Z b)=iterar k (Z (b-4))) :
    Alturas.Primero (PuentesP.Nucleo 16180 (9^n)) := by
  apply (par_nueve n).mpr
  rw [hb,show 32+2*n=b-4 by omega]
  exact ⟨k,k,he.symm⟩

theorem parte_resuelta (m : Nat) : Alturas.Primero (PuentesP.Nucleo 16180 (9^(2048*m+1006))) :=
  ajustar (n:=2048*m+1006) (b:=2^(13-2)*(2*m+1)) (k:=13+1) (by omega)
    (borde (k:=13) (d:=4) (by decide) m).1

#print axioms altura_exacta
#print axioms diecisiete
#print axioms borde
#print axioms parte_resuelta

def Cubierto (b : Nat) := ∃ k d m, (k,d) ∈ pares ∧ b=2^(k-2)*(2*m+1)

theorem reduccion : Mersenne ↔ ∀ n, ¬Cubierto (36+2*n) →
    Alturas.Primero (PuentesP.Nucleo 16180 (9^n)) := by
  constructor
  · exact fun h n _ => nueves.mp h n
  intro h
  have todos (b : Nat) (hb : 0<b) (hp : b%2=0) : Llega (Z b) := by
    induction b using Nat.strongRecOn with
    | ind b ih =>
      by_cases hl : b<36
      · exact inicial hb hl
      by_cases hc : Cubierto b
      · obtain ⟨k,d,m,hf,rfl⟩ := hc
        have cotas : ∀ t ∈ pares, 0<t.2 ∧ t.2%2=0 ∧ t.2<2^(t.1-2) := by decide +kernel
        have hh : 0<d ∧ d%2=0 ∧ d<2^(k-2) := cotas _ hf
        have hs : 2^(k-2)≤2^(k-2)*(2*m+1) := Nat.le_mul_of_pos_right _ (by omega)
        apply (mismo_fin ⟨k+1,k+1,(borde hf m).1⟩).mpr
        exact ih _ (by omega) (by omega) (by omega)
      let n := (b-36)/2
      have hn : b=36+2*n := by unfold n; omega
      have ht := (par_nueve n).mp (h n (by rwa [←hn]))
      rw [←hn,show 32+2*n=b-4 by omega] at ht
      exact (mismo_fin ht).mp (ih _ (by omega) (by omega) (by omega))
  intro b hb
  apply (salida b).mpr
  by_cases he : b%2=0
  · exact todos _ hb he
  have hh := impar (b/2)
  rw [show 2*(b/2)+1=b by omega,show 2*(b/2)+2=b+1 by omega] at hh
  exact (mismo_fin hh).mpr (todos _ (by omega) (by omega))

#print axioms reduccion
end PruebaM
