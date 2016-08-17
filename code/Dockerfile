FROM ocaml/opam:ubuntu-16.04_ocaml-4.02.3
RUN sudo apt-get update && sudo apt-get install -y \
  emacs24-nox \
  openjdk-8-jdk \
  vim
RUN opam install -y menhir
RUN \
  curl https://s3-eu-west-1.amazonaws.com/rgrig-data-for-papers/javats-VERSION.tar.bz2 \
  | tar xj \
  && cd javats-VERSION \
  && ./build.sh
ENV PATH $HOME/javats-VERSION/bin:$PATH
WORKDIR $HOME/javats-VERSION
CMD /bin/bash
