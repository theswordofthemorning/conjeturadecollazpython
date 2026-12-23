import CodexBPrefijosPrecio

/- Codex B · Una V elegida sin conocer el ganador da un testigo
   para la criba. La lista puede contener nombres a toda altura,
   aunque cada nombre concreto acabe por desaparecer. -/
namespace CodexBTestigoPrecio
open Salidas Reinicios CodexBRecordPrecio CodexBRecordFinito CodexBImparesDistintos
open CodexBLecturaCima CodexBPrefijosPrecio CodexBCabezaRecord CodexBPrecioTecho
open CodexBPrecioSexto CodexBPesoArbol CodexBEsperaPrecio
variable {b x i k N : ℕ}

theorem unos (k : ℕ) (u : ℕ) :
    iterar k (2^k*(u+1)-1)+1=3^k*(u+1) ∧ peso k (2^k*(u+1)-1)=k := by
  induction k generalizing u with
  | zero => simp [iterar,peso]
  | succ k ih =>
    have v : 0<2^k*(u+1) := by positivity
    have a : (2^(k+1)*(u+1)-1)%2=1 := by rw [pow_succ',mul_assoc];omega
    have e : T (2^(k+1)*(u+1)-1)=2^k*(3*u+2+1)-1 := by
      rw [T,ite_eq_right (by omega : (2^(k+1)*(u+1)-1)%2≠0),
        show 3*u+2+1=3*(u+1) by omega,mul_left_comm (2^k) 3,pow_succ',mul_assoc]
      omega
    obtain ⟨h,g⟩ := ih (3*u+2)
    rw [iterar,peso,a,e,h,g,pow_succ]
    exact ⟨by ring,by omega⟩

theorem maximo (h : peso k x=k) (l : 0<k) : Record x k := by
  refine ⟨l,?_⟩
  intro i a
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le a.le
  have t := Nat.pow_lt_pow_left (by decide : 2<3) (show j≠0 by omega)
  unfold Mayor
  rw [h,pow_add,pow_add,mul_assoc,mul_comm (3^i)]
  exact Nat.mul_lt_mul_of_pos_left
    (Nat.mul_lt_mul_of_lt_of_le t (Nat.pow_le_pow_right (by decide) (Cota.tope i x))
      (by positivity)) (by positivity)

theorem ganador (l : 0<k) :
    ∃ x i, Dirige x i ∧ iterar i x+1=3^k ∧ x<2^k := by
  have a : 1<2^k := Nat.one_lt_pow (by omega) (by decide)
  have c : 3^k%6=3 := by
    clear a
    induction k,l using Nat.le_induction with
    | base => decide
    | succ i _ g => rw [pow_succ,Nat.mul_mod,g]
  have bpos : 1<3^k := Nat.one_lt_pow (by omega) (by decide)
  let b := 3^k-2
  have r : b+1+1=3^k := by unfold b;omega
  obtain ⟨i,x,g⟩ := CodexBLecturaCima.existe (b:=b) (by omega)
  have p := g.1.1.1
  have e := g.1.1.2.1
  have f : Dirige x i := by unfold Dirige;rw [e,Nat.add_sub_cancel];exact g
  obtain ⟨h,u⟩ := unos k 0
  simp only [zero_add,mul_one] at h u
  have w := entrada (by omega : 0<2^k-1) (maximo u l)
    (show iterar k (2^k-1)=b+1 by omega)
  have t : 2^i*3^k≤2^k*3^peso i x := by
    have v := g.2 k _ w
    unfold Mejora at v
    rw [u] at v
    omega
  refine ⟨x,i,f,by omega,?_⟩
  have v := BasesPadres.cota i x
  rw [e] at v
  apply Nat.lt_of_mul_lt_mul_left (a:=2^k*3^peso i x)
  calc
    _ = 2^k*(3^peso i x*x) := mul_assoc _ _ _
    _ ≤ 2^k*(2^i*(b+1)) := Nat.mul_le_mul_left _ v
    _ < 2^k*(2^i*3^k) := Nat.mul_lt_mul_of_pos_left
        (Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)) (by positivity)
    _ ≤ _ := by rw [mul_comm _ (2^k)]; exact Nat.mul_le_mul_left _ t

theorem fuerza (d : Dirige x i) (l : x≤N) (h : 12*N^6<(iterar i x)^5) :
    Acepta N x := by
  obtain ⟨p,g⟩ := datos d
  have v := sitio_primero d rfl
  have a := profundidad v
  have u := BasesPadres.positivo i _ p
  have t : 2^i*N<3^peso i x*x := by
    by_contra! f
    have w := universal p (show Distintos x i from fun j l k e _=>distintos v j l.le k e)
    have z := (Cota.tope i x).trans a
    have b : (2^i*iterar i x)^6<(2^i*iterar i x)^6 := calc
      _ ≤ _ := w
      _ ≤ 12*iterar i x*(2^i*N)^6 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left f _)
      _ = ((2^i)^6*iterar i x)*(12*N^6) := by ring
      _ < ((2^i)^6*iterar i x)*(iterar i x)^5 :=
        Nat.mul_lt_mul_of_pos_left h (by positivity)
      _ = _ := by ring
    omega
  have w : ∃ j, 2^j*N<3^peso j x*x := ⟨i,t⟩
  have r : Cruce x N (Nat.find w) :=
    ⟨Nat.find_spec w,fun _ m=>le_of_not_gt (Nat.find_min w m)⟩
  exact ⟨p,l,_,r,CodexBCabezaRecord.antes (estricto r l) (Nat.find_min' w t) d⟩

end CodexBTestigoPrecio

#print axioms CodexBTestigoPrecio.ganador
#print axioms CodexBTestigoPrecio.fuerza

